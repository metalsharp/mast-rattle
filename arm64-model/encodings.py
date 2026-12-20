#!/usr/bin/env python3
# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0

"""encodings.py [--list]: compares the model's encodings with Arm's own machine-readable specification.

Arm's files are the package AARCHMRS_OPENSOURCE_A_profile_FAT, under the BSD 3-clause licence. $ARM_SPEC is the folder
that has Instructions.json. They give the bits, the conditions and the fields of each instruction. They don't say what
an instruction does, nor which of its words are undefined, so `check.sh` has to.

1. Of all 2^32 words, those that the model has must be ones that Arm gives to an instruction outside SVE and SME.
2. For each of Arm's encodings, every value of the bits that aren't a register or a constant is tried, and the model's
   registers must be those in Arm's register fields.
   The numbers of the system registers come from Registers.json.
3. Which of the model's instructions goes with which of Arm's must be as in encodings.txt, which was read line by line.
   `--write` writes that file anew, and then it has to be read again.

`--tested COUNT SEED` instead lists which of the instructions in encodings.txt `check.sh` never tries; with SPEC=1,
against Arm's specification.

`--list` prints how much of each of Arm's encodings the model has. `--quick` leaves out the first part.
"""

import collections
import concurrent.futures
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPEC = pathlib.Path(os.environ.get("ARM_SPEC", HERE / "../../../build/arm-spec/aarchmrs"))
PAIRS = HERE / "encodings.txt"
NAMES = HERE / "lean/.lake/build/bin/arm64-names"
REGISTERS = {"Rd", "Rn", "Rm", "Ra", "Rs", "Rt", "Rt2"}
NOT_OURS = {"reserved", "sme", "sve"}

Encoding = collections.namedtuple("Encoding", "name mnemonic mask value condition fields registers")


def bits(pattern, low):
    """The mask and the value of a pattern such as '1x0'."""
    pattern = pattern.strip("'")
    return (sum(1 << low + i for i, c in enumerate(reversed(pattern)) if c != "x"),
            sum(1 << low + i for i, c in enumerate(reversed(pattern)) if c == "1"))


def condition(e, fields):
    """A condition on `w`, in what both C and Python read. Every feature counts as present."""
    kind = e["_type"]
    if kind == "AST.Bool":
        return str(int(e["value"]))
    if kind == "AST.Function" and e["name"] == "IsFeatureImplemented":
        return "1"
    if kind == "AST.UnaryOp" and e["op"] == "!":
        return f"(1 - {condition(e['expr'], fields)})"
    assert kind == "AST.BinaryOp", e
    if e["op"] in ("&&", "||"):
        return f"({condition(e['left'], fields)} {'&' if e['op'] == '&&' else '|'} {condition(e['right'], fields)})"
    low, width = fields[e["left"]["value"]]
    values = e["right"]["values"] if e["op"] == "IN" else [e["right"]]
    tests = []
    for v in values:
        assert len(v["value"].strip("'")) == width, e
        mask, value = bits(v["value"], low)
        tests.append(f"((w & {mask:#x}) == {value:#x})")
    assert e["op"] in ("==", "!=", "IN"), e
    test = f"({' | '.join(tests)})"
    return f"(1 - {test})" if e["op"] == "!=" else test


def encodings():
    data = json.loads((SPEC / "Instructions.json").read_text())
    print("Arm's specification:", data["_meta"]["version"]["ref"])
    found = []

    def walk(node, mask, value, conditions, path):
        fields = {}
        for part in node["encoding"]["values"]:
            low, width = part["range"]["start"], part["range"]["width"]
            m, v = bits(part["value"]["value"], low)
            assert mask & m & (value ^ v) == 0, node["name"]
            mask, value = mask | m, value | v
            if "name" in part:
                fields[part["name"]] = low, width
        test = condition(node["condition"], fields)
        conditions = conditions if test == "1" else conditions + [test]
        if node["_type"] == "Instruction.Instruction":
            symbols = node["assembly"]["symbols"]
            mnemonic = symbols[0]["value"] if symbols else node["name"]
            named = (node.get("_meta") or {}).get("encoded_in", {})
            registers = {p["value"] for name, parts in named.items() for p in parts
                         if p.get("value") in REGISTERS and not re.search("imm|op", name)}
            if any([p.get("value") for p in parts] == ["M", "Rm"] for parts in named.values()):
                registers = registers - {"Rm"} | {"M:Rm"}
            found.append(Encoding(node["name"], mnemonic, mask, value, " & ".join(conditions) or "1", fields, registers))
        for child in node.get("children") or []:
            if child["_type"] != "Instruction.InstructionAlias" and not (not path and child["name"] in NOT_OURS):
                walk(child, mask, value, conditions, path + [node["name"]])

    walk(next(s for s in data["instructions"] if s["name"] == "A64"), 0, 0, [], [])
    return found


SWEEP = """
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct { uint32_t mask, value; int (*also)(uint32_t w); } Encoding;
%s
static const Encoding all[] = {%s};
enum { N = sizeof all / sizeof *all };
static uint64_t words[N], known[N], outside, twice;
static int near[2048][N + 1];
int main(int argc, char **argv) {
  uint64_t first = strtoull(argv[1], 0, 10), count = strtoull(argv[2], 0, 10);
  for (uint32_t top = 0; top < 2048; top++) {
    int n = 0;
    for (int i = 0; i < N; i++)
      if (((top << 21 ^ all[i].value) & all[i].mask & 0xFFE00000) == 0) near[top][n++] = i;
    near[top][n] = -1;
  }
  for (uint64_t at = 0; at < count; at++) {
    static int byte;
    if (at %% 8 == 0 && (byte = getchar()) == EOF) return 2;
    int model = byte >> at %% 8 & 1, found = 0;
    uint32_t w = (uint32_t)(first + at);
    for (const int *i = near[w >> 21]; *i >= 0; i++)
      if (((w ^ all[*i].value) & all[*i].mask) == 0 && all[*i].also(w)) {
        words[*i]++, known[*i] += model;
        if (found++) { if (twice++ < 3) printf("twice %%08x %%d\\n", w, *i); }
      }
    if (model && !found && outside++ < 5) printf("outside %%08x\\n", w);
  }
  printf("total %%llu %%llu\\n", outside, twice);
  for (int i = 0; i < N; i++) if (words[i]) printf("encoding %%d %%llu %%llu\\n", i, words[i], known[i]);
}
"""


def sweep(all_):
    """Arm's and the model's view of each of the 2^32 words."""
    tests = "\n".join(f"static int also{i}(uint32_t w) {{ return {e.condition}; }}" for i, e in enumerate(all_))
    table = ", ".join(f"{{{e.mask:#x}, {e.value:#x}, also{i}}}" for i, e in enumerate(all_))
    words, known = collections.Counter(), collections.Counter()
    outside = twice = 0
    examples = []
    with tempfile.TemporaryDirectory() as folder:
        source, made = pathlib.Path(folder, "sweep.c"), pathlib.Path(folder, "sweep")
        source.write_text(SWEEP % (tests, table))
        subprocess.run(["clang", "-O2", "-w", source, "-o", made], check=True)
        size = 1 << 25

        def part(first):
            model = subprocess.Popen([NAMES, str(first), str(size)], stdout=subprocess.PIPE)
            ours = subprocess.run([made, str(first), str(size)], stdin=model.stdout, capture_output=True, text=True, check=True)
            assert model.wait() == 0
            return ours.stdout

        with concurrent.futures.ThreadPoolExecutor(max(1, os.cpu_count() // 2 + 2)) as pool:
            for output in pool.map(part, range(0, 1 << 32, size)):
                for line in output.splitlines():
                    kind, *rest = line.split()
                    if kind == "total":
                        outside, twice = outside + int(rest[0]), twice + int(rest[1])
                    elif kind == "encoding":
                        words[int(rest[0])] += int(rest[1])
                        known[int(rest[0])] += int(rest[2])
                    elif len(examples) < 20:
                        examples.append(line)
    return words, known, outside, twice, examples


def expected(e, word):
    """The registers that Arm's fields name. With a lane's number, bit 20 is the register's or the number's."""
    def field(name):
        low, width = e.fields[name]
        return word >> low & (1 << width) - 1
    found = []
    for name in e.registers:
        if name == "M:Rm" or name == "Rm" and e.fields[name][1] == 4 and "size" in e.fields and field("size") == 2:
            found.append(16 * field("M") + field("Rm"))
        else:
            found.append(field(name))
    return sorted(found)


def tries(e, pick):
    """Words of one encoding: every value of its few bits that aren't a register's, or a sample if they are many."""
    taken = sum(((1 << e.fields[r][1]) - 1) << e.fields[r][0] for r in e.registers if r in e.fields)
    free = [i for i in range(32) if not e.mask >> i & 1]
    few = [i for i in free if not taken >> i & 1]
    for n in range(1 << len(few)) if len(few) <= 16 else [pick.getrandbits(len(few)) for _ in range(1 << 16)]:
        word = e.value | sum(1 << i for k, i in enumerate(few) if n >> k & 1)
        for _ in range(1 if len(few) > 6 else 64):
            w = word | pick.getrandbits(32) & taken & ~e.mask
            if eval(e.condition, {"w": w}):
                yield w


def kind_of(model):
    """What `arm64-names` says, without registers and numbers."""
    kind = re.sub(r"0x[0-9a-f]+#\d+|\{ size.*?\}|\b\d+\b|[(){},]|Instr\.|\w+ := |none|some", " ", model)
    return " ".join(kind.split())


def tested(count, seed):
    """Which of the instructions in encodings.txt `check.sh` tries and finds the same."""
    # A processor's svc and brk go to the system, so only the specification can be asked for them.
    groups = [("all", count)] + ([("call", "2000")] if os.environ.get("SPEC") else [])
    checks = [subprocess.run([HERE / "check.sh", group, n, seed, "--words"], capture_output=True, text=True,
                             env=dict(os.environ, LINES_SHOWN="1000000000")) for group, n in groups]
    output = "".join(check.stdout for check in checks)
    words = re.findall(r"^tested ([0-9a-f]+)$", output, re.M)
    said = subprocess.run([NAMES], input="".join(f"{w}\n" for w in words), capture_output=True, text=True, check=True)
    tried = collections.Counter(kind_of(line) for line in said.stdout.splitlines())
    ours = [line.split(" = ")[0] for line in PAIRS.read_text().splitlines()]
    for kind in ours:
        if not tried[kind]:
            print("never:", kind)
    few = [tried[kind] for kind in ours if tried[kind]]
    print("\n".join(line for line in output.splitlines() if "differ" in line.lower() and "; 0 differ" not in line))
    print(f"{len(few)} of {len(ours)} instructions were tried, the rarest {min(few)} times, in {len(words)} tests that agree")
    return any(check.returncode for check in checks) or len(few) < len(ours)


def each(all_):
    """What the model takes each encoding for, and where its registers differ from Arm's."""
    pick = random.Random(1)
    tried = [(e, w) for e in all_ for w in tries(e, pick)]
    said = subprocess.run([NAMES], input="".join(f"{w:08x}\n" for _, w in tried), capture_output=True, text=True,
                          check=True).stdout.splitlines()
    assert len(said) == len(tried)
    kinds, wrong, same = collections.defaultdict(set), [], 0
    for (e, word), model in zip(tried, said):
        if model == "none":
            continue
        kinds[e.name].add(kind_of(model))
        ours = sorted(int(r, 16) for r in re.findall(r"0x([0-9a-f]+)#5\b", model))
        theirs = expected(e, word)
        if "Multiply.smulh" in model or "Multiply.umulh" in model or "structure" in model and e.mask & e.value & 31 << 16 == 31 << 16:
            theirs = sorted(theirs + [31])  # the model keeps these fields, which Arm fixes at 31
        if model == "Instr.hint" or ours == theirs:
            same += 1
        else:
            wrong.append((word, e.name, model, theirs))
    return kinds, wrong, same


def system_registers():
    """The words that read and write x0 for the model's system registers, by Arm's numbers, and what the model says."""
    words = {}
    for register in json.loads((SPEC / "Registers.json").read_text()):
        if register.get("name") in ("NZCV", "FPCR", "FPSR") and register.get("state") == "AArch64":
            for accessor in register["accessors"]:
                parts = {k: int(v["value"].strip("'"), 2) for k, v in accessor["encoding"][0]["encodings"].items()}
                reads = accessor["name"].startswith("A64.MRS")
                number = parts["op0"] << 19 | parts["op1"] << 16 | parts["CRn"] << 12 | parts["CRm"] << 8 | parts["op2"] << 5
                word = 0xD5000000 | reads << 21 | number
                words[word] = f"Instr.{'read' if reads else 'write'}System (SystemRegister.{register['name'].lower()}) 0x00#5"
    said = subprocess.run([NAMES], input="".join(f"{w:08x}\n" for w in words), capture_output=True, text=True, check=True)
    assert len(words) == 6
    return [(w, "system register", model, right) for (w, right), model in zip(words.items(), said.stdout.splitlines())
            if model.replace("(", "").replace(")", "") != right.replace("(", "").replace(")", "")]


def main():
    subprocess.run(["lake", "build", "arm64-names"], cwd=HERE / "lean", check=True, stdout=subprocess.DEVNULL)
    if "--tested" in sys.argv:
        sys.exit(tested(*sys.argv[sys.argv.index("--tested") + 1:][:2]))
    all_ = encodings()
    kinds, wrong, same = each(all_)
    wrong += system_registers()
    for word, name, model, theirs in wrong[:20]:
        print(f"DIFFERS {word:08x}: {name} has {theirs}, the model {model}")
    print(f"{same} words of {len(kinds)} encodings have Arm's registers; {len(wrong)} differ", flush=True)
    pairs = collections.defaultdict(set)
    for e in all_:
        for kind in kinds[e.name]:
            pairs[kind].add(e.mnemonic)
    pairs = [f"{kind} = {' '.join(sorted(names))}" for kind, names in sorted(pairs.items())]
    if "--write" in sys.argv:
        PAIRS.write_text("\n".join(pairs) + "\n")
    changed = sorted(set(pairs) ^ set(PAIRS.read_text().splitlines()))
    for line in changed[:20]:
        print("NEW" if line in pairs else "GONE", line)
    print(f"{len(pairs)} of the model's instructions, {len(changed)} differences from encodings.txt")
    words, known, outside, twice, examples = (0, 0, 0, 0, []) if "--quick" in sys.argv else sweep(all_)
    if "--list" in sys.argv:
        for i, e in enumerate(all_):
            part = f"{known[i]} of {words[i]}" if words and known[i] != words[i] else "all" if words else ""
            print(f"{e.name} {e.mnemonic} [{part}] = {', '.join(sorted(kinds[e.name])) or '-'}")
    untried = [e.name for i, e in enumerate(all_) if words and known[i] and not kinds[e.name]]
    if untried:
        print("The second part missed:", *untried)
    if words:
        for line in examples:
            if outside or "--list" in sys.argv:
                print(line)
        print(f"{sum(known.values())} words of all 2^32 are in the model; {outside} of them are not Arm's")
    sys.exit(bool(wrong or outside or changed or untried) or not same)


if __name__ == "__main__":
    main()
