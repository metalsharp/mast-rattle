#!/usr/bin/env python3
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0

"""assemble.py EXPORTS IMPORTS OUTPUT: compiles a program's MIR to a Mach-O object file for arm64.

It runs in stage0.sh's WORK folder, which has the module Whole. Each line of EXPORTS has a C symbol, the path
of a function of the last crate, and its C signature. The object has only what these need. A line of IMPORTS
has the same, for a function that C has: the body that Rattle gives it is never used. Nothing here is proved.

A signature has a letter for each argument, then `>` and one for the result: `i` for what goes in a general
register, `d` for a double and `s` for a float. Rattle has a float's bits in either case. Without a signature
all are general. An argument that C passes on the stack must have 8 bytes.
"""

import hashlib
import os
import pathlib
import pickle
import re
import subprocess
import threading
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
ANTT = os.environ.get("ANTT", "antt")
JOBS = int(os.environ.get("JOBS", "8"))
# Items in each run of antt. A run spends most of its time loading the program, so larger batches are cheaper,
# but a run of 240 items holds about 1.8 GB: RATTLE_ARM64_BATCH sets it.
BATCH = int(os.environ.get("RATTLE_ARM64_BATCH", "24"))
if BATCH < 1:
    sys.exit("RATTLE_ARM64_BATCH must be at least 1")

# What a function called from C may use of its caller's stack, in units of 4096 bytes: RATTLE_STACK_PAGES, from 1
# to 4095, for programs whose threads have larger stacks and enter Rattle again from C while Rattle is running.
STACK_PAGES = int(os.environ.get("RATTLE_STACK_PAGES", "32"))
if not 1 <= STACK_PAGES <= 4095:
    sys.exit("RATTLE_STACK_PAGES must be from 1 to 4095")

TRAPS = {"routine_item R.Overflow": 0xB0F, "routine_item R.Panic": 0xDEA}


def evaluate(name, items):
    """The lines of `Output.antt` for these items. Each run of antt is a process of its own."""
    listed = "".join(f"{item} ∷ " for item in items) + "[]"
    pathlib.Path(f"src/{name}.antt").write_text(
        (HERE / "imports").read_text()
        + "from Build.Whole use value as Whole\n"
        + f"abbrev pub value : List String\nvalue = lines_of Whole ({listed})\n"
    )
    ran = subprocess.run(
        [ANTT, "nf", "--whole", "--step-limit", "400000000000", f"src/{name}.antt", "value"],
        capture_output=True, text=True)
    if ran.returncode:
        said = ran.stdout[-4000:] + ran.stderr[-4000:]
        # The lines of many large items may be too long a list for antt's printer: each half goes on its own.
        if "too deep to print" in said and len(items) > 1:
            half = len(items) // 2
            declare([f"{name}a", f"{name}b"])
            return evaluate(f"{name}a", items[:half]) + evaluate(f"{name}b", items[half:])
        sys.exit(f"error: {name}: {said}")
    return re.findall(r'"([^"]*)"', ran.stdout)


DECLARING = threading.Lock()


def declare(names):
    """Makes these modules of the project."""
    with DECLARING:
        declare_now(names)


def declare_now(names):
    library = pathlib.Path("src/Lib.antt")
    declared = library.read_text().splitlines()
    library.write_text("".join(
        f"{line}\n" for line in dict.fromkeys(declared + [f"pub mod {name}" for name in names])))


def parse(lines):
    """Pairs of an item's head and its lines."""
    found = []
    for line in lines:
        if line.startswith("item "):
            _, kind, align, item = line.split(" ", 3)
            found.append((item, kind, int(align), []))
        else:
            found[-1][3].append(line)
    return found


def needs(lines):
    for line in lines:
        if line.startswith("r "):
            yield line[2:]
        elif line.startswith("p "):
            yield line.split(" ", 2)[2]


def collect(roots, foreign):
    """Every item that the roots need, with its lines, but for those that C has."""
    items, waiting, batch = {}, list(dict.fromkeys(roots)), 0
    seen = set(waiting) | foreign
    while waiting:
        cuts = [waiting[i:i + BATCH] for i in range(0, len(waiting), BATCH)]
        print(f"arm64: {len(items)} items, {len(waiting)} more", file=sys.stderr)
        names = [f"Arm64Items{batch + i}" for i in range(len(cuts))]
        batch += len(cuts)
        declare(names)
        with ThreadPoolExecutor(JOBS) as pool:
            results = list(pool.map(evaluate, names, cuts))
        waiting = []
        for lines in results:
            for item, kind, align, body in parse(lines):
                items[item] = (kind, align, body)
                for other in needs(body):
                    if other not in seen and not other.startswith("routine_item "):
                        seen.add(other)
                        waiting.append(other)
    return items


def kept(roots, foreign, place):
    """`collect`, whose result stays in `place` for a later run on the very same program."""
    roots = list(roots)
    key = hashlib.sha256(repr((roots, sorted(foreign))).encode())
    for path in sorted(HERE.glob("src/*.antt")):
        key.update(path.read_bytes())
    for path in sorted([*pathlib.Path("src").glob("Mir*.antt"), pathlib.Path("Functions"), pathlib.Path("statics")]):
        key.update(f"{path} {path.stat().st_size} {path.stat().st_mtime_ns}\n".encode())
    key = key.hexdigest()
    if place.exists():
        with place.open("rb") as file:
            if pickle.load(file) == key:
                print("arm64: the items of the last run", file=sys.stderr)
                return pickle.load(file)
    items = collect(roots, foreign)
    new = place.with_suffix(".new")
    with new.open("wb") as file:
        pickle.dump(key, file)
        pickle.dump(items, file)
    new.replace(place)
    return items


def callers_of_linux(items):
    return [item for item, (_, _, body) in items.items()
            if any(other.startswith("routine_item (R.SystemCall ") for other in needs(body))]


def symbol(item):
    return f'"_{item}"'


def code_text(body):
    lines = iter(body)
    for line in lines:
        kind, rest = line.split(" ", 1)
        if kind in "af":
            continue
        if kind == "w":
            yield f".long {int(rest):#010x}"
            continue
        assert kind == "r", line
        word = int(next(lines)[2:])
        if word == 0x14000000:
            yield f"b {symbol(rest)}"
        else:
            assert word & 0x9FFFFFE0 == 0x90000000, hex(word)
            register = word & 31
            assert int(next(lines)[2:]) == 0x91000000 + register * 33
            yield f"adrp x{register}, {symbol(rest)}@PAGE"
            yield f"add x{register}, x{register}, {symbol(rest)}@PAGEOFF"


def data_text(body):
    for line in body:
        kind, _, rest = line.partition(" ")
        if kind == "b":
            numbers = rest.split()
            for i in range(0, len(numbers), 32):
                yield ".byte " + ", ".join(numbers[i:i + 32])
        elif kind == "z":
            yield f".space {rest}"
        else:
            assert kind == "p", line
            addend, item = rest.split(" ", 1)
            yield f".quad {symbol(item)} + {addend}"


# Rattle passes six words in x0 to x5 and the rest on the stack, has its result in x8, and the stack's limit in
# x23. C passes eight in x0 to x7, and floats in registers of their own.
FLOATS = {"d": ("x", "d"), "s": ("w", "s")}


def places(arguments):
    """For each argument: its kind, and which one it is in C's registers of that kind, or on the stack."""
    general = floating = stacked = 0
    for kind in arguments:
        if kind == "i" and general < 8:
            yield kind, general
            general += 1
        elif kind != "i" and floating < 8:
            yield kind, floating
            floating += 1
        else:
            yield "stack", stacked
            stacked += 1


def entry(name, target, signature):
    """What C calls. Going down, no move overwrites what a later one reads."""
    arguments, _, result = (signature or "iiiiii>i").partition(">")
    room = (max(len(arguments) - 6, 0) * 8 + 15) // 16 * 16
    yield f".globl _{name}\n.p2align 2\n_{name}:"
    yield f"sub sp, sp, #{room + 32}\nstp x29, x30, [sp, #{room}]\nstr x23, [sp, #{room + 16}]\nadd x29, sp, #{room}"
    for index, (kind, at) in reversed(list(enumerate(places(arguments)))):
        to = index if index < 6 else 9
        if kind == "stack":
            yield f"ldr x{to}, [x29, #{32 + 8 * at}]"
        elif kind == "i":
            if to != at:
                yield f"mov x{to}, x{at}"
        else:
            yield "fmov {0}{2}, {1}{3}".format(*FLOATS[kind], to, at)
        if index >= 6:
            yield f"str x9, [sp, #{8 * (index - 6)}]"
    yield f"sub x23, sp, #{STACK_PAGES}, lsl #12\nbl {target}"
    yield "fmov {1}0, {0}8".format(*FLOATS[result]) if result in FLOATS else "mov x0, x8"
    yield f"ldr x23, [sp, #{room + 16}]\nldp x29, x30, [sp, #{room}]\nadd sp, sp, #{room + 32}\nret"


def leaving(target, name, signature):
    """What Rattle calls for a function of C's. Going up, no move overwrites what a later one reads."""
    arguments, _, result = (signature or "iiiiii>i").partition(">")
    placed = list(places(arguments))
    room = (sum(kind == "stack" for kind, _ in placed) * 8 + 15) // 16 * 16
    yield f".p2align 2\n{target}:\nstp x29, x30, [sp, #-16]!\nmov x29, sp"
    if room:
        yield f"sub sp, sp, #{room}"
    for index, (kind, at) in enumerate(placed):
        source = index if index < 6 else 9
        if index >= 6:
            yield f"ldr x9, [x29, #{16 + 8 * (index - 6)}]"
        if kind == "stack":
            yield f"str x{source}, [sp, #{8 * at}]"
        elif kind == "i":
            if source != at:
                yield f"mov x{at}, x{source}"
        else:
            yield "fmov {1}{3}, {0}{2}".format(*FLOATS[kind], source, at)
    yield f"bl _{name}"
    yield "fmov {0}8, {1}0".format(*FLOATS[result]) if result in FLOATS else "mov x8, x0"
    yield "mov sp, x29\nldp x29, x30, [sp], #16\nret"


def functions():
    """The last crate's functions, by path."""
    found = {}
    text = re.sub(r"\s+", " ", pathlib.Path("Functions").read_text())
    for id, path in re.findall(r"\((\d+), ((?:\(?\d+ ∷ )+)", text):
        found.setdefault("".join(chr(int(code)) for code in re.findall(r"\d+", path)), []).append(id)
    return found


def listed(file, known):
    """Each symbol of a list, with its function's item and signature."""
    for line in pathlib.Path(file).read_text().splitlines():
        if line.strip():
            name, path, *signature = line.split()
            ids = known.get(path, [])
            if len(ids) != 1:
                sys.exit(f"error: {len(ids)} functions are named {path}")
            yield name, f"function_item (callee {ids[0]} C.no_args)", "".join(signature)


def main():
    output = sys.argv[3]
    known = functions()
    exports, imports = list(listed(sys.argv[1], known)), list(listed(sys.argv[2], known))
    entries = {name: target for name, target, _ in exports}
    foreign = {target: (name, signature) for name, target, signature in imports}
    items = kept(entries.values(), set(foreign), pathlib.Path(f"{pathlib.Path(output).stem}.items"))
    for item in callers_of_linux(items):
        print(f"arm64: a system call of Linux's stops the process: {item}", file=sys.stderr)

    missing = [item for item, (kind, _, _) in items.items() if kind == "missing"]
    for item in missing:
        if not item.startswith("function_item "):
            sys.exit(f"error: there is no value for {item}")
    # RATTLE_OPTIMIZE=0 makes the backend's own instructions the object's, and otherwise clang optimizes them.
    if os.environ.get("RATTLE_OPTIMIZE", "1") != "0":
        sys.path.insert(0, str(HERE))
        sys.dont_write_bytecode = True
        import optimize
        pathlib.Path("arm64.ll").write_text(optimize.optimized(items, exports, imports, STACK_PAGES))
        subprocess.run(["clang", "-arch", "arm64", "-mmacosx-version-min=27.0", "-O2", "-Wno-override-module",
                        "-c", "arm64.ll", "-o", output], check=True)
    else:
        as_it_is(items, exports, entries, foreign, output)
    for item in missing:
        print(f"not compiled: {item}", file=sys.stderr)
    lost = [name for name, target in entries.items() if target in missing]
    if lost:
        sys.exit(f"error: not compiled: {' '.join(lost)}")
    print(f"arm64: {len(items)} items in {output}", file=sys.stderr)


def as_it_is(items, exports, entries, foreign, output):
    text = [".build_version macos, 27, 0", ".text"]
    for name, target, signature in exports:
        text += entry(name, symbol(target), signature)
    used = {other for _, _, body in items.values() for other in needs(body)}
    for target, (name, signature) in foreign.items():
        if target in used:
            text += leaving(symbol(target), name, signature)
    for name, code in TRAPS.items():
        text += [".p2align 2", f"{symbol(name)}:", f"brk #{code:#x}"]
    for name in sorted({other for _, _, body in items.values() for other in needs(body)
                        if other.startswith("routine_item (R.SystemCall ")}):
        text += [".p2align 2", f"{symbol(name)}:", "brk #0x5c"]
    for item, (kind, align, body) in items.items():
        if kind == "missing":
            text += [".text", ".p2align 2", f"{symbol(item)}:", f"b {symbol('routine_item R.Overflow')}"]
            continue
        if kind == "code":
            section = ".text"
        elif kind == "data":
            section = ".section __DATA,__data"
        elif any(line.startswith("p ") for line in body):
            section = ".section __DATA,__const"
        else:
            section = ".section __TEXT,__const"
        text += [section, f".p2align {align.bit_length() - 1}", f"{symbol(item)}:"]
        text += code_text(body) if kind == "code" else data_text(body)
    text.append(".subsections_via_symbols")
    # Loads of slots whose value a register still holds become moves; RATTLE_FORWARD=0 turns that off.
    if os.environ.get("RATTLE_FORWARD", "1") != "0":
        sys.path.insert(0, str(HERE))
        sys.dont_write_bytecode = True
        import forward
        text, gone = forward.optimize("\n".join(text).split("\n"))
        print(f"forward.py: {gone} loads forwarded", file=sys.stderr)
    pathlib.Path("arm64.s").write_text("\n".join(text) + "\n")
    subprocess.run(["clang", "-arch", "arm64", "-c", "arm64.s", "-o", output], check=True)


main()
