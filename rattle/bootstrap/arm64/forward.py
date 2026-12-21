# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0

"""forward.py: store-to-load forwarding over the arm64 backend's assembly, in each straight run of code.

The backend keeps every value in a slot of the frame, at x29 less an offset, and loads it again where it is used.
Within a straight run of instructions, a load of a slot whose value a register still holds becomes `mov` from that
register, or `nop` when it is the same register. Each instruction keeps its place, so no branch moves. Nothing here
is proved: what this pass may assume is listed below, and anything it doesn't decode makes it forget all it knows.

- A run starts at the function's label, at each target of a branch in the function, and after an unconditional
  branch, a return or anything this pass doesn't decode. A call forgets everything too, since the callee may
  write any slot whose address went out and any register.
- A slot is 8 bytes at a fixed offset from x29. A store of any size into it, or one through a register that holds a
  known address of the frame, changes what is known of the slots it overlaps. A store through any other register,
  sp included, forgets every slot.
- A register's value is a name: a fresh one when an instruction writes it, the same as another's after `mov`, and
  "frame address k" after `add` or `sub` of an immediate to x29.
- A write of x29 forgets every slot.

`python3 forward.py IN.s [OUT.s]` rewrites one file and prints how many loads went.
"""

import re
import sys

NOP = 0xD503201F

# Kinds of the instructions this pass knows.
LOAD64, STORE, LOAD_OTHER, WRITES_RD, FP, BRANCH, CBRANCH, CALL, END, PAIR, UNKNOWN = range(11)


def sign(value, bits):
    return value - (1 << bits) if value & (1 << (bits - 1)) else value


def memory(word):
    """For a load or store of a general register with an immediate offset and no writeback: (is_load, size,
    base, offset, rt, signed), else None."""
    size = 1 << (word >> 30)
    rt = word & 31
    rn = (word >> 5) & 31
    if word & 0x3B000000 == 0x39000000:
        # Unsigned offset, scaled.
        opc = (word >> 22) & 3
        offset = ((word >> 10) & 0xFFF) * size
    elif word & 0x3B200C00 == 0x38000000:
        # Unscaled, LDUR and STUR.
        opc = (word >> 22) & 3
        offset = sign((word >> 12) & 0x1FF, 9)
    else:
        return None
    if word & 0x04000000:
        # SIMD and floating point.
        return ("fp", opc & 1 == 1 or opc == 3, size if opc < 2 else 16, rn, offset)
    if opc == 0:
        return (False, size, rn, offset, rt, False)
    if opc == 1:
        return (True, size, rn, offset, rt, False)
    # Sign-extending loads, and prefetch.
    if size == 8:
        return None
    return (True, size, rn, offset, rt, True)


def target(word, at):
    """Where a branch at word `at` goes, in words, or None."""
    if word & 0x7C000000 == 0x14000000:
        return at + sign(word & 0x3FFFFFF, 26)
    if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 == 0x34000000:
        return at + sign((word >> 5) & 0x7FFFF, 19)
    if word & 0x7E000000 == 0x36000000:
        return at + sign((word >> 5) & 0x3FFF, 14)
    return None


class Run:
    def __init__(self):
        self.reg = {}
        self.slot = {}
        self.names = 0

    def forget(self):
        self.reg = {}
        self.slot = {}

    def fresh(self):
        self.names += 1
        return ("v", self.names)

    def name(self, r):
        if r == 29:
            return ("frame", 0)
        if r not in self.reg:
            self.reg[r] = self.fresh()
        return self.reg[r]

    def write(self, r, value=None):
        if r == 31:
            return
        if r == 29:
            self.forget()
            return
        self.reg[r] = value if value is not None else self.fresh()

    def frame(self, base, offset):
        """The offset from x29 of an address, or None."""
        if base == 31:
            return None
        v = self.name(base)
        if v[0] == "frame":
            return v[1] + offset
        return None

    def stored(self, at, size, value):
        if at is None:
            self.slot = {}
            return
        for k in [k for k in self.slot if k < at + size and at < k + 8]:
            del self.slot[k]
        if value is not None and size == 8:
            self.slot[at] = value

    def holder(self, value, prefer):
        if self.reg.get(prefer) == value:
            return prefer
        for r, v in sorted(self.reg.items()):
            if v == value and r != 31 and r != 18:
                return r
        return None


def rewrite(words):
    """The function's words, with loads forwarded, and how many went. `words` has ints, or None for a line of text
    that is an instruction this pass doesn't read (a branch or address to a symbol)."""
    starts = {0}
    for at, word in enumerate(words):
        if word is None:
            continue
        t = target(word, at)
        if t is not None and 0 <= t < len(words):
            starts.add(t)
        # ADR's address may be jumped to.
        if word & 0x9F000000 == 0x10000000:
            t = at + sign(((word >> 5) & 0x7FFFF) << 2 | (word >> 29) & 3, 21) // 4
            if 0 <= t < len(words):
                starts.add(t)
    out = list(words)
    gone = 0
    run = Run()
    for at, word in enumerate(words):
        if at in starts:
            run.forget()
        if word is None:
            # A text line: a branch or call to a symbol, or ADRP and ADD of one. All may leave or write any register.
            run.forget()
            continue
        m = memory(word)
        if m is not None and m[0] == "fp":
            _, is_load, size, base, offset = m
            if not is_load:
                run.stored(run.frame(base, offset), size, None)
            continue
        if m is not None:
            is_load, size, base, offset, rt, signed = m
            at_frame = run.frame(base, offset)
            if not is_load:
                value = run.name(rt) if rt != 31 else ("zero",)
                run.stored(at_frame, size, value if size == 8 else None)
                continue
            if size == 8 and at_frame is not None and at_frame in run.slot:
                value = run.slot[at_frame]
                if value == ("zero",):
                    out[at] = 0xAA1F03E0 | rt
                    run.write(rt)
                    gone += 1
                    continue
                r = run.holder(value, rt)
                if r == rt:
                    out[at] = NOP
                    gone += 1
                    continue
                if r is not None:
                    out[at] = 0xAA0003E0 | r << 16 | rt
                    run.write(rt, value)
                    gone += 1
                    continue
                run.write(rt, value)
                continue
            run.write(rt)
            if size == 8 and at_frame is not None and rt != 31 and rt != 29:
                run.slot[at_frame] = run.reg[rt]
            continue
        kind = word & 0x1E000000
        if word & 0x1C000000 == 0x10000000:
            # Data processing with an immediate.
            rd = word & 31
            rn = (word >> 5) & 31
            if word & 0x7F000000 in (0x11000000, 0x51000000) and word & 0x80000000 and rn == 29:
                # ADD or SUB of an immediate to x29, 64 bits, no flags.
                imm = ((word >> 10) & 0xFFF) << (12 if word & 0x400000 else 0)
                run.write(rd, ("frame", imm if word & 0x40000000 == 0 else -imm))
            elif word & 0x7F000000 in (0x11000000, 0x51000000) and word & 0x80000000 and rn != 31 and \
                    rd != 31 and (word >> 10) & 0xFFF == 0 and run.name(rn)[0] == "frame":
                run.write(rd, run.name(rn))
            else:
                run.write(rd)
            continue
        if word & 0x0E000000 == 0x0A000000:
            # Data processing with registers. ORR Xd, XZR, Xm is a move.
            rd = word & 31
            if word & 0xFFE0FFE0 == 0xAA0003E0:
                rm = (word >> 16) & 31
                run.write(rd, run.name(rm) if rm != 31 else None)
            else:
                run.write(rd)
            continue
        if word & 0x0E000000 == 0x0E000000:
            # SIMD and floating point: some write a general register, always Rd.
            run.write(word & 31)
            continue
        if word & 0xFC000000 == 0x14000000 or word & 0xFFFFFC1F in (0xD61F0000, 0xD65F0000):
            run.forget()
            continue
        if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 in (0x34000000, 0x36000000):
            # A conditional branch: the run goes on where it doesn't jump.
            continue
        if word == NOP:
            continue
        # Calls, pairs, atomics, writeback, system instructions and anything else.
        run.forget()
    return out, gone


# The instructions that the backend prints as text, each one word.
TEXT = {"b", "bl", "adrp", "add", "sub", "mov", "str", "stp", "ldr", "ldp", "ret", "fmov", "brk", "blr", "br"}

LABEL = re.compile(r'^("[^"]*"|[A-Za-z_][\w.$]*):\s*$')


def optimize(lines):
    """The lines of a whole file of the backend's assembly, rewritten, and how many loads went."""
    out = []
    gone = 0
    body = []
    in_text = False

    def flush():
        nonlocal gone
        if not body:
            return
        # Only a body of instructions, each one word, is read; any other line leaves it as it is.
        if any(not l.startswith(".long 0x") and l.split(" ", 1)[0] not in TEXT for l in body):
            out.extend(body)
            body.clear()
            return
        words = [int(l[6:], 16) if l.startswith(".long 0x") else None for l in body]
        new, n = rewrite(words)
        gone += n
        for l, w, v in zip(body, words, new):
            out.append(l if w is None or w == v else ".long 0x%08x" % v)
        body.clear()

    for line in lines:
        if line.startswith(".text"):
            flush()
            in_text = True
            out.append(line)
        elif line.startswith(".section") or line.startswith(".data") or line.startswith(".const"):
            flush()
            in_text = False
            out.append(line)
        elif not in_text:
            out.append(line)
        elif line.startswith(".long 0x"):
            body.append(line)
        elif line.startswith(".") and body:
            # A directive inside a function: the function is left as it is.
            body.append(line)
        elif line.startswith("."):
            out.append(line)
        elif LABEL.match(line):
            flush()
            out.append(line)
        else:
            body.append(line)
    flush()
    return out, gone


if __name__ == "__main__":
    lines = open(sys.argv[1]).read().split("\n")
    new, gone = optimize(lines)
    loads = sum(1 for l in lines if l.startswith(".long 0x") and (int(l[6:], 16) & 0xFFC00000 in (0xF9400000,) or int(l[6:], 16) & 0xFFE00C00 == 0xF8400000))
    print("loads of 64 bits:", loads, "forwarded:", gone)
    if len(sys.argv) > 2:
        open(sys.argv[2], "w").write("\n".join(new))
