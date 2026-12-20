#!/usr/bin/env python3
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0

"""names.py [COUNT [SEED]]: compares which instruction the model takes each word for with LLVM's disassembler.

LLVM's tables come from elsewhere, so this finds a mistake in an encoding that tests on a processor could miss.
It fails if the model knows a word that LLVM doesn't, or if a register or a constant differs. It doesn't compare
names: `--pairs` lists which of the model's instructions goes with which of LLVM's, to be read. LLVM is $LLVM, or Homebrew's.
"""

import collections
import os
import pathlib
import random
import re
import struct
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
LLVM = os.environ.get("LLVM", "/opt/homebrew/opt/llvm/bin")
GROUPS = [8, 9, 10, 11, 4, 6, 12, 14, 5, 13, 7, 15]  # bits 25 to 28: all but the reserved ones, SME and SVE


def signed(n):
    n %= 1 << 64
    return n - (1 << 64) if n >> 63 else n


def registers(name, operands):
    """The numbers of LLVM's registers, without those that it adds to what the encoding has."""
    operands = re.sub(r"\{ ?(v\d+)[^}]*\}", r"\1", operands)  # a list is its first
    found = [31 if r in ("xzr", "wzr", "sp", "wsp") else int(r[1:])
             for r in re.findall(r"\b(?:[xwvqdshb]\d+|xzr|wzr|sp|wsp)\b", operands)]
    return [found[0], found[2], found[4]] if name.startswith("casp") else found


def vector_constant(name, operands, numbers, single):
    lane = (re.search(r"\.\d*([bhsd])$", name) or [0, ""])[1] or (operands[0] if single else "d")
    width = {"b": 8, "h": 16, "s": 32, "d": 64}[lane]
    if "." in operands:
        form = {"h": "<e", "s": "<f", "d": "<d"}[lane]
        bits = int.from_bytes(struct.pack(form, float(re.search(r"#(-?[\d.]+)", operands)[1])), "little")
    else:
        shift = numbers[1] if len(numbers) > 1 else 0
        bits = numbers[0] % (1 << 64) << shift
        bits |= (1 << shift) - 1 if "msl" in operands else 0
        bits ^= (1 << width) - 1 if name.startswith("mvni") else 0
    bits %= 1 << width
    return {signed(bits if single else sum(bits << at for at in range(0, 64, width)))}


def constants(model, name, operands, pc):
    numbers = [int(n, 0) for n in re.findall(r"(?<![\w.])-?0x[0-9a-f]+|(?<![\w.])-?\d+\b(?!\.)", operands)]
    if model.startswith(("Instr.moveImmediate", "Instr.orImmediate", "Instr.fmovImmediate")):
        return vector_constant(name, operands, numbers, model.startswith("Instr.fmov"))
    if "lsl #" in operands and len(numbers) > 1:
        numbers.append(numbers[0] << numbers[-1])
    if model.startswith(("Instr.adr", "Instr.branch")) or "Addressing.literal" in model:  # LLVM gives the target, and the model the distance
        numbers += [n - pc for n in numbers] + [n - (pc & ~4095) for n in numbers]
    narrow = {signed(n % (1 << 32)) for n in numbers}
    return {0} | {signed(n) for n in numbers} | narrow


def main():
    plain = [a for a in sys.argv[1:] if not a.startswith("--")]
    count, seed = int(plain[0]) if plain else 1200000, int(plain[1]) if len(plain) > 1 else 1
    subprocess.run(["lake", "build", "arm64-names"], cwd=HERE / "lean", check=True, stdout=subprocess.DEVNULL)
    pick = random.Random(seed)
    words = [pick.getrandbits(32) & ~(15 << 25) | GROUPS[i % len(GROUPS)] << 25 for i in range(count)]
    names = subprocess.run([HERE / "lean/.lake/build/bin/arm64-names"], input="".join(f"{w:08x}\n" for w in words),
                           capture_output=True, text=True, check=True).stdout.splitlines()
    with tempfile.TemporaryDirectory() as folder:
        source, made = f"{folder}/words.s", f"{folder}/words.o"
        pathlib.Path(source).write_text("".join(f".inst {w:#x}\n" for w in words))
        subprocess.run([f"{LLVM}/llvm-mc", "-triple=arm64-apple-macos27", "-filetype=obj", source, "-o", made], check=True)
        listing = subprocess.run(
            [f"{LLVM}/llvm-objdump", "-d", "--mattr=+all", "-M", "no-aliases", "--no-show-raw-insn", made],
            capture_output=True, text=True, check=True).stdout
    lines = [line.split("\t", 1)[1].strip() for line in listing.splitlines() if re.match(r" *[0-9a-f]+:", line)]
    assert len(names) == len(lines) == count

    same, wrong, pairs, missing = 0, [], collections.defaultdict(set), collections.Counter()
    for i, (word, model, line) in enumerate(zip(words, names, lines)):
        name, _, operands = line.partition("\t")
        operands = operands.split(";")[0].strip()
        if model == "none":
            if "<unknown>" not in line:
                missing[name.split(".")[0]] += 1
            continue
        if "<unknown>" in line:
            wrong.append((word, model, "LLVM doesn't know it"))
            continue
        kind = re.sub(r"0x[0-9a-f]+#\d+|\{ size.*?\}|\b\d+\b|[(){}]|Instr\.|\w+ := |none|some", " ", model)
        pairs[" ".join(kind.split())].add(name.split(".")[0])
        ours = [int(r, 16) for r in re.findall(r"0x([0-9a-f]+)#5", model)]
        theirs = registers(name, operands)
        if "Multiply.smulh" in model or "Multiply.umulh" in model:
            ours.pop(2)  # the model keeps a field that these two ignore
        if "structure" in model and re.search(r", #\d+$", operands) or name == "mov" and "Logic.orr" in model:
            theirs.append(31)
        numbers = {signed(int(n, 16)) for n in re.findall(r"0x([0-9a-f]+)#64", model)}
        if model.startswith("Instr.movz false"):
            numbers = {signed(n % (1 << 32)) for n in numbers}  # the register has only these bits
        if line == "rmif":  # LLVM 23 gives no more than its name
            same += 1
        elif model != "Instr.hint" and sorted(ours) != sorted(theirs):
            wrong.append((word, model, line))
        elif not numbers <= constants(model, name, operands, 4 * i):
            wrong.append((word, model, line))
        else:
            same += 1
    if "--pairs" in sys.argv:
        for kind, found in sorted(pairs.items()):
            print(f"{kind} = {', '.join(sorted(found))}")
        print("Only LLVM has:", " ".join(sorted(missing)))
    for word, model, line in wrong[:20]:
        print(f"DIFFERS {word:08x}: {model} | {line}")
    print(f"{same} words are the same to both, of {len(pairs)} kinds; {sum(missing.values())} are not in the model; "
          f"{len(wrong)} differ")
    sys.exit(bool(wrong) or not same)


main()
