#!/usr/bin/env python3
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0

"""assemble.py EXPORTS OUTPUT: compiles a program's MIR to a Mach-O object file for arm64.

It runs in stage0.sh's WORK folder, which has the module Whole. Each line of EXPORTS has a C symbol and
a function's path. The object has only what these need. Nothing here is proved.
"""

import os
import pathlib
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
ANTT = os.environ.get("ANTT", "antt")
JOBS = int(os.environ.get("JOBS", "8"))
BATCH = 24

# What a function called from C may use of its caller's stack, in units of 4096 bytes.
STACK_PAGES = 32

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
        sys.exit(f"error: {name}: {ran.stdout[-4000:]}{ran.stderr[-4000:]}")
    return re.findall(r'"([^"]*)"', ran.stdout)


def declare(names):
    """Makes these modules of the project."""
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


def collect(roots):
    """Every item that the roots need, with its lines."""
    items, waiting, batch = {}, list(dict.fromkeys(roots)), 0
    seen = set(waiting)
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


def symbol(item):
    return f'"_{item}"'


def code_text(body):
    lines = iter(body)
    for line in lines:
        kind, rest = line.split(" ", 1)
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


# The registers of C's convention are those of Rattle's, but for the result and the stack's limit.
ENTRY = """.globl _{name}
.p2align 2
_{name}:
stp x29, x30, [sp, #-32]!
mov x29, sp
str x23, [sp, #16]
sub x23, sp, #{pages}, lsl #12
bl {target}
mov x0, x8
ldr x23, [sp, #16]
ldp x29, x30, [sp], #32
ret
"""


def main():
    exports, output = sys.argv[1], sys.argv[2]
    entries = {}
    for line in pathlib.Path(exports).read_text().splitlines():
        if line.strip():
            name, path = line.split()
            ids = re.findall(r"\b\d+\b", pathlib.Path(f"Export_{name}").read_text())
            if len(ids) != 1:
                sys.exit(f"error: {len(ids)} functions are named {path}")
            entries[name] = f"function_item (callee {ids[0]} C.no_args)"
    items = collect(entries.values())

    text = [".build_version macos, 27, 0", ".text"]
    for name, target in entries.items():
        text.append(ENTRY.format(name=name, target=symbol(target), pages=STACK_PAGES))
    for name, code in TRAPS.items():
        text += [".p2align 2", f"{symbol(name)}:", f"brk #{code:#x}"]
    missing = []
    for item, (kind, align, body) in items.items():
        if kind == "missing":
            missing.append(item)
            if not item.startswith("function_item "):
                sys.exit(f"error: there is no value for {item}")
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
    pathlib.Path("arm64.s").write_text("\n".join(text) + "\n")
    subprocess.run(["clang", "-arch", "arm64", "-c", "arm64.s", "-o", output], check=True)
    for item in missing:
        print(f"not compiled: {item}", file=sys.stderr)
    lost = [name for name, target in entries.items() if target in missing]
    if lost:
        sys.exit(f"error: not compiled: {' '.join(lost)}")
    print(f"arm64: {len(items)} items in {output}", file=sys.stderr)


main()
