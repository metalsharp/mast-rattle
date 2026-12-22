# Copyright 2026 MetalSharp
# SPDX-License-Identifier: Apache-2.0

"""optimize.py: the backend's code as LLVM's, so that clang optimizes it.

The backend keeps every value in the frame, and makes a call for the smallest function. This pass reads the words
that it made, one function at a time, and writes what they do as LLVM IR: the program's meaning is still what the
backend gave it, and LLVM only finds a faster way to do the same. It is tested, not proved.

What it relies on:

- The backend says what lies together in a frame (`f DEPTH SIZE`) and how many parameters a function has (`a COUNT`).
  An address of one object never leads to another, so each is an `alloca` of its own. Objects that share bytes, one
  after the other, are one. An address outside every object stops the build.
- A call names its target and puts its arguments in x0 to x5 and at `sp`, the place for its result in x7, and its
  result comes back in x8. x23 has the lowest address that the stack may reach. Nothing else outlives a call.
- A system call of Linux's, as Rattle's `core` makes to print why it panics, stops the process.
- An instruction that this pass doesn't know stops the build, and so does a use of flags that it can't follow.
- Loads and stores of memory may be merged and moved as LLVM does with any program's that have no data race. The
  atomic operations and calls to C keep their order.
- Arithmetic on floating-point numbers is done by the very instructions that the backend chose, as LLVM may swap
  operands, which shows in the bits of a NaN.
"""

import re
import sys

ATTRIBUTES = 'nounwind null_pointer_is_valid "frame-pointer"="non-leaf" "target-cpu"="apple-m1"'
TRAPS = {"routine_item R.Overflow": "trap_overflow", "routine_item R.Panic": "trap_panic"}
FLOATS = {"d": "double", "s": "float"}
CONDITIONS = {0: "eq", 1: "ne", 2: "uge", 3: "ult", 8: "ugt", 9: "ule", 10: "sge", 11: "slt", 12: "sgt", 13: "sle"}


class Unknown(Exception):
    pass


def sign(value, bits):
    return value - (1 << bits) if value & (1 << (bits - 1)) else value


def quoted(name):
    return '@"' + name.replace("\\", "\\5C").replace('"', "\\22") + '"'


def wrap(n):
    return sign(n % 2 ** 64, 64)


def body_words(body):
    """The function's words, where an item is named (`("b", item)` and `("a", register, item)`), its parameters, and
    its frame's objects."""
    words, objects, count = [], [], None
    lines = iter(body)
    for line in lines:
        kind, rest = line.split(" ", 1)
        if kind == "a":
            count = int(rest)
        elif kind == "f":
            depth, size = map(int, rest.split())
            objects.append((-depth, -depth + size))
        elif kind == "w":
            words.append(int(rest))
        else:
            word = int(next(lines)[2:])
            if word == 0x14000000:
                words.append(("b", rest))
            else:
                next(lines)
                words.append(("a", word & 31, rest))
                words.append(None)
    if count is None:
        raise Unknown("no layout")
    return words, count, objects


def target(word, at):
    if not isinstance(word, int):
        return None
    if word >> 26 == 0b000101:
        return at + sign(word & 0x3FFFFFF, 26)
    if word & 0xFF000010 == 0x54000000 or word & 0x7E000000 == 0x34000000:
        return at + sign(word >> 5 & 0x7FFFF, 19)
    return None


def leaves(word):
    """Whether nothing goes on to the next word."""
    return isinstance(word, tuple) and word[0] == "b" or \
        isinstance(word, int) and (word >> 26 == 0b000101 or word == 0xD65F03C0 or word & 0xFFE0001F == 0xD4200000)


class Function:
    """One function's IR. A value is ("n", number), ("f", offset from x29), ("t", offset from sp), ("a", item) or
    ("v", name). Registers are followed within a block, and those that another block reads go through a slot."""

    def __init__(self, module, item, body):
        self.module, self.item = module, item
        self.words, self.count, objects = body_words(body)
        self.out, self.names, self.slots = [], 0, {}
        self.stacked = max(self.count - 6, 0)
        for i in range(2, 9):
            objects.append((-8 * i, -8 * i + 8))
        if self.stacked:
            objects.append((16, 16 + 8 * self.stacked))
        self.objects = []
        for low, high in sorted(o for o in objects if o[1] > o[0]):
            if self.objects and low < self.objects[-1][1]:
                self.objects[-1][1] = max(self.objects[-1][1], high)
            else:
                self.objects.append([low, high])

    # ---- Text

    def emit(self, text):
        self.out.append("  " + text)

    def fresh(self, text):
        self.names += 1
        name = f"%v{self.names}"
        self.out.append(f"  {name} = {text}")
        return name

    def value(self, v):
        kind, it = v
        if kind == "n":
            return str(wrap(it))
        if kind == "v":
            return it
        if kind == "a":
            return self.fresh(f"ptrtoint ptr {self.module.symbol(it)} to i64")
        if kind == "f":
            return self.fresh(f"ptrtoint ptr {self.place(it, 0)} to i64")
        if kind == "u":
            return "undef"
        raise Unknown(f"an address of the stack is a value: {v}")

    def place(self, offset, size):
        for i, (low, high) in enumerate(self.objects):
            if low <= offset and offset + size <= high and (offset < high or size == 0):
                if offset == high and i + 1 < len(self.objects) and self.objects[i + 1][0] == offset:
                    continue
                return f"%o{i}" if offset == low else self.fresh(f"getelementptr i8, ptr %o{i}, i64 {offset - low}")
        if size == 0:
            # Something without bytes: its address is never used.
            return "inttoptr (i64 16 to ptr)"
        raise Unknown(f"{size} bytes at {offset} are in no object")

    # ---- Registers

    def get(self, r, zero=True):
        if r == 31 and zero:
            return ("n", 0)
        if r == 31:
            return ("t", 0)
        if r == 29:
            return ("f", 0)
        if r not in self.regs:
            if r in self.live_in:
                self.regs[r] = ("v", self.fresh(f"load i64, ptr %x{r}"))
            else:
                self.regs[r] = ("u", 0)
        return self.regs[r]

    def set(self, r, v):
        if r in (29, 31):
            raise Unknown(f"x{r} is written")
        self.regs[r] = v

    def text(self, r):
        return self.value(self.get(r))

    def low(self, r, bits):
        v = self.get(r)
        if v[0] == "n":
            return str(sign(v[1] % 2 ** bits, bits))
        return self.fresh(f"trunc i64 {self.value(v)} to i{bits}")

    def wide(self, name, bits, signed=False):
        return ("v", self.fresh(f"{'sext' if signed else 'zext'} i{bits} {name} to i64"))

    # ---- Instructions

    def add(self, a, b, minus):
        """a + b, or a - b."""
        if b[0] == "n":
            n = wrap(-b[1] if minus else b[1])
            if n == 0:
                return a
            if a[0] in "ft":
                return (a[0], a[1] + n)
            if a[0] == "n":
                return ("n", (a[1] + n) % 2 ** 64)
            # As an address, so that LLVM still sees what it points into.
            base = self.fresh(f"inttoptr i64 {self.value(a)} to ptr")
            return ("v", self.fresh(f"ptrtoint ptr {self.fresh(f'getelementptr i8, ptr {base}, i64 {n}')} to i64"))
        if not minus and a[0] == "n":
            return self.add(b, a, False)
        return ("v", self.fresh(f"{'sub' if minus else 'add'} i64 {self.value(a)}, {self.value(b)}"))

    def address(self, rn, offset, size):
        base = self.get(rn, zero=False)
        if base[0] == "f":
            return self.place(base[1] + offset, size)
        if base[0] == "t":
            at = base[1] + offset
            if at < 0 or at % 8 or size != 8:
                raise Unknown("an odd place on the stack")
            self.slots[at] = True
            return f"%t{at}"
        p = self.fresh(f"inttoptr i64 {self.value(base)} to ptr")
        return p if offset == 0 else self.fresh(f"getelementptr i8, ptr {p}, i64 {offset}")

    def flags(self, kind, a, b, carry=None):
        """What the flags came from: "sub" or "add" of two values, with the carry in, or "float"."""
        for name, v in (("a", a), ("b", b)):
            self.emit(f"store i64 {v}, ptr %flag_{name}")
        if carry is not None:
            self.emit(f"store i1 {carry}, ptr %flag_c")
        self.flag, self.flag_values = kind, (a, b, carry)

    def flag_operands(self):
        if self.flag is None:
            raise Unknown("the flags come from nowhere")
        if self.flag_values is None:
            self.flags_read.add(self.block)
            a, b = (self.fresh(f"load i64, ptr %flag_{n}") for n in "ab")
            self.flag_values = a, b, self.fresh("load i1, ptr %flag_c") if self.flag.endswith("c") else None
        return self.flag_values

    def carry(self):
        a, b, c = self.flag_operands()
        if self.flag == "sub":
            return self.fresh(f"icmp uge i64 {a}, {b}")
        if self.flag == "add":
            return self.fresh(f"icmp ult i64 {self.fresh(f'add i64 {a}, {b}')}, {a}")
        if self.flag in ("addc", "subc"):
            if self.flag == "subc":
                b = self.fresh(f"xor i64 {b}, -1")
            s = self.fresh(f"add i64 {a}, {b}")
            first = self.fresh(f"icmp ult i64 {s}, {a}")
            total = self.fresh(f"add i64 {s}, {self.fresh(f'zext i1 {c} to i64')}")
            return self.fresh(f"or i1 {first}, {self.fresh(f'icmp ult i64 {total}, {s}')}")
        raise Unknown(f"the carry of {self.flag}")

    def condition(self, n):
        if self.flag == "sub" and n in CONDITIONS:
            a, b, _ = self.flag_operands()
            return self.fresh(f"icmp {CONDITIONS[n]} i64 {a}, {b}")
        if self.flag == "float":
            nzcv, _, _ = self.flag_operands()
            bit = lambda k: self.fresh(f"trunc i64 {self.fresh(f'lshr i64 {nzcv}, {k}')} to i1")
            flip = lambda v: self.fresh(f"xor i1 {v}, true")
            tests = {0: lambda: bit(30), 1: lambda: bit(29), 2: lambda: bit(31), 3: lambda: bit(28),
                     4: lambda: self.fresh(f"and i1 {bit(29)}, {flip(bit(30))}"),
                     5: lambda: flip(self.fresh(f"xor i1 {bit(31)}, {bit(28)}")),
                     6: lambda: self.fresh(f"and i1 {flip(bit(30))}, {flip(self.fresh(f'xor i1 {bit(31)}, {bit(28)}'))}")}
            v = tests[n >> 1]()
            return flip(v) if n & 1 else v
        if n in (2, 3):
            c = self.carry()
            return c if n == 2 else self.fresh(f"xor i1 {c}, true")
        raise Unknown(f"condition {n} of {self.flag}")

    def by_asm(self, text, inputs, result, extra=""):
        """An instruction as it is: `inputs` has pairs of a type and a value."""
        kinds = {"double": "w", "float": "w", "<16 x i8>": "w", "i64": "r", "i32": "r"}
        constraints = ",".join(["=" + kinds[result]] + [kinds[t] for t, _ in inputs]) + extra
        return self.fresh(f'call {result} asm "{text}", "{constraints}"({", ".join(f"{t} {v}" for t, v in inputs)}) nounwind')

    def vector(self, n, kind):
        """The low bits of a vector register, as a double or float."""
        v = self.vectors.get(n)
        if v is None:
            raise Unknown(f"v{n} is read and wasn't set in this block")
        if kind == "double":
            return self.fresh(f"bitcast i64 {v} to double")
        return self.fresh(f"bitcast i32 {self.fresh(f'trunc i64 {v} to i32')} to float")

    def set_vector(self, n, kind, v):
        if kind == "double":
            self.vectors[n] = self.fresh(f"bitcast double {v} to i64")
        elif kind == "float":
            self.vectors[n] = self.fresh(f"zext i32 {self.fresh(f'bitcast float {v} to i32')} to i64")
        else:
            self.vectors[n] = v

    def float(self, w):
        """Scalar floating point and its moves."""
        d, n, m, a = w & 31, w >> 5 & 31, w >> 16 & 31, w >> 10 & 31
        kind, letter = {0: ("float", "s"), 1: ("double", "d")}.get(w >> 22 & 3, (None, None))
        general = w & 0x7F20FC00
        if general == 0x1E200000 and w & 0x5F20FC00 == 0x1E200000 and kind:
            long, op = w >> 31, w >> 16 & 31
            r, rk = ("x", "i64") if long else ("w", "i32")
            if op == 7:
                self.set_vector(d, None, self.text(n) if long else self.value(self.wide(self.low(n, 32), 32)))
            elif op == 6:
                v = self.vectors.get(n)
                if v is None:
                    raise Unknown("a vector from another block")
                self.set(d, ("v", v) if long else self.wide(self.fresh(f"trunc i64 {v} to i32"), 32))
            elif op in (2, 3):
                v = self.by_asm(f"{'us'[op == 2]}cvtf ${{0:{letter}}}, ${{1:{r}}}", [(rk, self.text(n) if long else self.low(n, 32))], kind)
                self.set_vector(d, kind, v)
            elif op in (24, 25):
                v = self.by_asm(f"fcvtz{'su'[op & 1]} ${{0:{r}}}, ${{1:{letter}}}", [(kind, self.vector(n, kind))], rk)
                self.set(d, ("v", v) if long else self.wide(v, 32))
            else:
                raise Unknown(f"{w:#x}")
            return
        if w & 0xFF200C00 == 0x1E200800 and kind and w >> 12 & 15 in (0, 1, 2, 3):
            name = ("fmul", "fdiv", "fadd", "fsub")[w >> 12 & 15]
            v = self.by_asm(f"{name} ${{0:{letter}}}, ${{1:{letter}}}, ${{2:{letter}}}",
                            [(kind, self.vector(n, kind)), (kind, self.vector(m, kind))], kind)
            return self.set_vector(d, kind, v)
        if w & 0xFF3FFC00 in (0x1E204000, 0x1E20C000, 0x1E214000, 0x1E21C000) and kind:
            name = ("fmov", "fabs", "fneg", "fsqrt")[w >> 15 & 3]
            v = self.by_asm(f"{name} ${{0:{letter}}}, ${{1:{letter}}}", [(kind, self.vector(n, kind))], kind)
            return self.set_vector(d, kind, v)
        if w & 0xFFFFFC00 == 0x1E22C000:
            return self.set_vector(d, "double", self.by_asm("fcvt ${0:d}, ${1:s}", [("float", self.vector(n, "float"))], "double"))
        if w & 0xFFFFFC00 == 0x1E624000:
            return self.set_vector(d, "float", self.by_asm("fcvt ${0:s}, ${1:d}", [("double", self.vector(n, "double"))], "float"))
        if w & 0xFF20FC1F == 0x1E202000 and kind:
            v = self.by_asm(f"fcmp ${{1:{letter}}}, ${{2:{letter}}}\\0Amrs $0, nzcv",
                            [(kind, self.vector(n, kind)), (kind, self.vector(m, kind))], "i64", ",~{cc}")
            return self.flags("float", v, "0")
        if w & 0xFF208000 == 0x1F000000 and kind:
            v = self.by_asm(f"fmadd ${{0:{letter}}}, ${{1:{letter}}}, ${{2:{letter}}}, ${{3:{letter}}}",
                            [(kind, self.vector(r, kind)) for r in (n, m, a)], kind)
            return self.set_vector(d, kind, v)
        raise Unknown(f"{w:#x}")

    def call(self, function):
        """`blr x8`."""
        room = self.get(7)
        kind, item = self.get(8)
        stack = []
        if kind == "a":
            if item.startswith("routine_item (R.SystemCall "):
                # Of Linux's, which macOS doesn't have, so the process stops here.
                self.emit("call void @trap_system() noreturn")
                self.regs = {r: ("u", 0) for r in range(18)}
                self.vectors = {}
                self.regs[8] = ("n", 0)
                return
            known = self.module.functions.get(item)
            if known is None:
                raise Unknown(f"a call to {item}")
            count = known
            name = self.module.symbol(item)
        else:
            count, name = 6, self.fresh(f"inttoptr i64 {self.value((kind, item))} to ptr")
        arguments = [f"i64 {self.text(i) if i < count else 'undef'}" for i in range(6)]
        arguments += [f"i64 {self.value(room)}", "i64 %limit"]
        for i in range(count - 6):
            self.slots[8 * i] = True
            arguments.append(f"i64 {self.fresh(f'load i64, ptr %t{8 * i}')}")
        result = self.fresh(f"call fastcc i64 {name}({', '.join(arguments)})")
        self.regs = {r: ("u", 0) for r in range(18)}
        self.vectors = {}
        self.regs[8] = ("v", result)

    def one(self, w, at):
        """The instruction `w`, but for branches."""
        d, n, m = w & 31, w >> 5 & 31, w >> 16 & 31
        top = w >> 24
        if w == 0xD503201F:
            return
        if top in (0x91, 0xD1, 0xB1, 0xF1):
            # Add and subtract an immediate.
            imm = (w >> 10 & 0xFFF) << (12 if w >> 22 & 1 else 0)
            if w >> 23 & 1:
                raise Unknown(f"{w:#x}")
            minus, sets = bool(top & 0x40), bool(top & 0x20)
            a = self.get(n, zero=False)
            if sets:
                if n == 31:
                    raise Unknown("the flags of sp")
                self.flags("sub" if minus else "add", self.value(a), str(wrap(imm)))
                if d != 31:
                    self.set(d, self.add(a, ("n", imm), minus))
                return
            return self.set(d, self.add(a, ("n", imm), minus))
        if w & 0xBFE0FC00 == 0x8B206000:
            # The same of a register, where sp and x29 may be the first.
            return self.set(d, self.add(self.get(n, zero=False), self.get(m), bool(w >> 30 & 1)))
        if w & 0x9F20FC00 == 0x8B000000 and not w >> 22 & 3:
            minus, sets = bool(w >> 30 & 1), bool(w >> 29 & 1)
            a, b = self.get(n), self.get(m)
            if sets:
                self.flags("sub" if minus else "add", self.value(a), self.value(b))
            if d != 31 or not sets:
                self.set(d, self.add(a, b, minus))
            return
        if w & 0x9FE0FC00 == 0x9A000000:
            # With carry.
            minus, sets = bool(w >> 30 & 1), bool(w >> 29 & 1)
            c = self.carry()
            a, b = self.text(n), self.text(m)
            other = self.fresh(f"xor i64 {b}, -1") if minus else b
            s = self.fresh(f"add i64 {self.fresh(f'add i64 {a}, {other}')}, {self.fresh(f'zext i1 {c} to i64')}")
            if sets:
                self.flags("subc" if minus else "addc", a, b, c)
            if d != 31:
                self.set(d, ("v", s))
            return
        if w & 0x9F20FC00 == 0x8A000000 and w >> 29 & 3 != 3 and not w >> 22 & 3:
            op = ("and", "or", "xor")[w >> 29 & 3]
            a, b = self.get(n), self.get(m)
            if op == "or" and n == 31:
                return self.set(d, b)
            if a[0] == b[0] == "n":
                return self.set(d, ("n", {"and": a[1] & b[1], "or": a[1] | b[1], "xor": a[1] ^ b[1]}[op]))
            return self.set(d, ("v", self.fresh(f"{op} i64 {self.value(a)}, {self.value(b)}")))
        if w & 0xFFE0FFE0 == 0x2A0003E0:
            return self.set(d, self.wide(self.low(m, 32), 32))
        if w & 0xFF800000 == 0xD2800000:
            return self.set(d, ("n", (w >> 5 & 0xFFFF) << 16 * (w >> 21 & 3)))
        if w & 0xFF800000 == 0xF2800000:
            shift = 16 * (w >> 21 & 3)
            kind, old = self.get(d)
            if kind != "n":
                raise Unknown("movk of what isn't a number")
            return self.set(d, ("n", old & ~(0xFFFF << shift) | (w >> 5 & 0xFFFF) << shift))
        if w & 0x3A000000 == 0x38000000 and not w & 0x04000000:
            # Loads and stores.
            size, opc = 1 << (w >> 30), w >> 22 & 3
            if w >> 24 & 1:
                offset = (w >> 10 & 0xFFF) * size
            elif not w & 0x200C00:
                offset = sign(w >> 12 & 0x1FF, 9)
            else:
                return self.atomic(w, d, n, m, size)
            if opc > 1:
                raise Unknown(f"{w:#x}")
            bits = 8 * size
            if opc == 0:
                v = self.text(d) if size == 8 else self.low(d, bits)
                return self.emit(f"store i{bits} {v}, ptr {self.address(n, offset, size)}, align 1")
            v = self.fresh(f"load i{bits}, ptr {self.address(n, offset, size)}, align 1")
            return self.set(d, ("v", v) if size == 8 else self.wide(v, bits))
        if w & 0x3FA07C00 == 0x08A07C00 or w & 0x3FFFFC00 == 0x08DFFC00:
            return self.atomic(w, d, n, m, 1 << (w >> 30))
        if w & 0xFFC00000 in (0xD3400000, 0x93400000) or w & 0xFFC00000 == 0x53000000:
            # Shifts by a number, and extension.
            right, left, signed = w >> 16 & 63, w >> 10 & 63, w >> 24 == 0x93
            if w >> 24 == 0x53:
                if right or left not in (7, 15):
                    raise Unknown(f"{w:#x}")
                return self.set(d, self.wide(self.low(n, left + 1), left + 1))
            if right == 0 and left in (7, 15, 31):
                return self.set(d, self.wide(self.low(n, left + 1), left + 1, signed))
            if left == 63:
                return self.set(d, ("v", self.fresh(f"{'ashr' if signed else 'lshr'} i64 {self.text(n)}, {right}")))
            if not signed and left + 1 == right:
                return self.set(d, ("v", self.fresh(f"shl i64 {self.text(n)}, {63 - left}")))
            raise Unknown(f"{w:#x}")
        if w & 0xFFE0F000 == 0x9AC02000 and w >> 10 & 3 != 3:
            count = self.fresh(f"and i64 {self.text(m)}, 63")
            return self.set(d, ("v", self.fresh(f"{('shl', 'lshr', 'ashr')[w >> 10 & 3]} i64 {self.text(n)}, {count}")))
        if w & 0xFFE0F800 == 0x9AC00800:
            # Division by zero gives zero.
            a, b = self.text(n), self.text(m)
            zero = self.fresh(f"icmp eq i64 {b}, 0")
            safe = self.fresh(f"select i1 {zero}, i64 1, i64 {b}")
            if w >> 10 & 1:
                raise Unknown("a signed division")
            return self.set(d, ("v", self.fresh(f"select i1 {zero}, i64 0, i64 {self.fresh(f'udiv i64 {a}, {safe}')}")))
        if w & 0xFFE00000 == 0x9B000000:
            v = self.fresh(f"mul i64 {self.text(n)}, {self.text(m)}")
            a = w >> 10 & 31
            if a != 31 or w >> 15 & 1:
                v = self.fresh(f"{'sub' if w >> 15 & 1 else 'add'} i64 {self.text(a)}, {v}")
            return self.set(d, ("v", v))
        if w & 0xFFE0FC00 in (0x9BC07C00, 0x9B407C00):
            extend = "zext" if w >> 23 & 1 else "sext"
            a, b = (self.fresh(f"{extend} i64 {self.text(r)} to i128") for r in (n, m))
            high = self.fresh(f"lshr i128 {self.fresh(f'mul i128 {a}, {b}')}, 64")
            return self.set(d, ("v", self.fresh(f"trunc i128 {high} to i64")))
        if w & 0xFFFF0FE0 == 0x9A9F07E0:
            return self.set(d, self.wide(self.condition(w >> 12 & 15 ^ 1), 1))
        if w & 0xFFFFFC00 == 0xDAC01000:
            return self.set(d, ("v", self.fresh(f"call i64 @llvm.ctlz.i64(i64 {self.text(n)}, i1 false)")))
        if w & 0xFFFFFC00 == 0xDAC00000:
            return self.set(d, ("v", self.fresh(f"call i64 @llvm.bitreverse.i64(i64 {self.text(n)})")))
        if w & 0xFFFFFC00 == 0x0E205800:
            # Ones in each byte, which `addv` adds up after this.
            v = self.fresh(f"bitcast i64 {self.vectors[n]} to <8 x i8>")
            v = self.fresh(f"call <8 x i8> @llvm.ctpop.v8i8(<8 x i8> {v})")
            self.vectors[d] = self.fresh(f"bitcast <8 x i8> {v} to i64")
            return
        if w & 0xFFFFFC00 == 0x0E31B800:
            v = self.fresh(f"bitcast i64 {self.vectors[n]} to <8 x i8>")
            v = self.fresh(f"call i8 @llvm.vector.reduce.add.v8i8(<8 x i8> {v})")
            self.vectors[d] = self.fresh(f"zext i8 {v} to i64")
            return
        if w & 0xFFFFF0FF == 0xD50330BF:
            return self.emit("fence seq_cst")
        if w >> 24 & 0x5E == 0x1E or w >> 24 == 0x1F:
            return self.float(w)
        raise Unknown(f"{w:#x}")

    def atomic(self, w, d, n, m, size):
        bits = 8 * size
        p = self.fresh(f"inttoptr i64 {self.text(n)} to ptr")
        known = w & 0x3FFFFFFF
        if known & 0x3FFFFC00 == 0x08DFFC00:
            v = self.fresh(f"load atomic i{bits}, ptr {p} seq_cst, align {size}")
            return self.set(d, ("v", v) if size == 8 else self.wide(v, bits))
        if known & 0x3FE0FC00 == 0x08E0FC00:
            # CAS: the old value is in the register of the second operand, and what was there comes back in it.
            old, new = (self.text(r) if size == 8 else self.low(r, bits) for r in (m, d))
            pair = self.fresh(f"cmpxchg ptr {p}, i{bits} {old}, i{bits} {new} seq_cst seq_cst, align {size}")
            v = self.fresh(f"extractvalue {{ i{bits}, i1 }} {pair}, 0")
            return self.set(m, ("v", v) if size == 8 else self.wide(v, bits))
        if known & 0x3FE0FC00 in (0x38E00000, 0x38E08000):
            op = "xchg" if known >> 15 & 1 else "add"
            it = self.text(m) if size == 8 else self.low(m, bits)
            v = self.fresh(f"atomicrmw {op} ptr {p}, i{bits} {it} seq_cst, align {size}")
            return self.set(d, ("v", v) if size == 8 else self.wide(v, bits))
        raise Unknown(f"{w:#x}")

    # ---- Blocks

    def uses(self, w):
        """The registers that an instruction reads and writes, as far as liveness needs: too many reads do no harm,
        and too many writes do."""
        if w is None:
            return set(), set()
        if isinstance(w, tuple):
            return (set(), {w[1]}) if w[0] == "a" else (set(), set())
        d, n, m, a = w & 31, w >> 5 & 31, w >> 16 & 31, w >> 10 & 31
        if w == 0xD63F0100:
            return set(range(9)), set(range(18))
        if w == 0xD65F03C0:
            return {8}, set()
        if w >> 26 == 0b000101 or w & 0xFF000010 == 0x54000000 or w == 0xD503201F:
            return set(), set()
        if w & 0xFF800000 == 0xD2800000:
            return set(), {d}
        read = {d, n, m, a}
        if w & 0x3A000000 == 0x38000000 and not w & 0x04000000 and (w >> 24 & 1 or not w & 0x200C00):
            return (read, set()) if not w >> 22 & 3 else ({n}, {d})
        if w >> 24 in (0x91, 0xD1, 0xB1, 0xF1, 0xD3, 0x93, 0x53):
            return {n}, {d}
        if w & 0x9F20FC00 == 0x8A000000 and n == 31:
            return {m}, {d}
        return read, set()

    def compile(self):
        words = self.words
        # The stack check, and what makes the frame.
        begin = words.index(0xA9BF7BFD)
        if words[begin + 1] != 0x910003FD or words[begin + 2] != 0x9100011F or words[begin - 1] != ("b", "routine_item R.Overflow") \
                or words[begin - 2] != 0x5400004A or words[begin - 3] != 0xEB17011F:
            raise Unknown("the start isn't known")
        head = words[:begin - 3]
        if len(head) == 1 and head[0] & 0xFFC003FF == 0xD10003E8:
            self.size = head[0] >> 10 & 0xFFF
        else:
            n = 0
            for w in head[:-1]:
                if w & 0xFF80001F not in (0xD2800011, 0xF2800011):
                    raise Unknown("the start isn't known")
                n |= (w >> 5 & 0xFFFF) << 16 * (w >> 21 & 3)
            if head[-1] != 0xCB3163E8:
                raise Unknown("the start isn't known")
            self.size = n
        first = begin + 3
        starts = {first}
        for at in range(first, len(words)):
            t = target(words[at], at)
            if t is not None:
                starts.add(t)
                if not leaves(words[at]):
                    starts.add(at + 1)
            if leaves(words[at]):
                starts.add(at + 1)
        end = len(words)
        order = sorted(s for s in starts if s < end)
        ends = dict(zip(order, order[1:] + [end]))
        after = {}
        for s in order:
            last = words[ends[s] - 1]
            follow = [] if leaves(last) or ends[s] == end else [ends[s]]
            t = target(last, ends[s] - 1)
            if t is not None:
                follow.append(t)
            after[s] = follow
        # What each block reads before it writes, and then what it needs in all.
        reads, writes = {}, {}
        for s in order:
            r, d = set(), set()
            for w in words[s:ends[s]]:
                a, b = self.uses(w)
                r |= a - d
                d |= b
            reads[s], writes[s] = r - {29, 31}, d
        live = {s: set(reads[s]) for s in order}
        changed = True
        while changed:
            changed = False
            for s in reversed(order):
                new = reads[s] | set().union(*(live.get(t, set()) for t in after[s])) - writes[s]
                if new != live[s]:
                    live[s], changed = new, True
        entry_live = {0, 1, 2, 3, 4, 5, 7}
        used = set()
        flag_at = {}
        reached = {first}
        self.flags_read, back = set(), set()
        for s in order:
            if s not in reached:
                continue
            self.out.append(f"b{s}:")
            self.block = s
            self.regs, self.vectors = {}, {}
            self.live_in = live[s] & self.stored if s != first else live[s] & entry_live
            if s == first:
                self.regs = {r: ("v", f"%a{r}") for r in entry_live}
                self.live_in = set()
            self.flag, self.flag_values = flag_at.get(s, (None,))[0], None
            done = False
            for at in range(s, ends[s]):
                w = words[at]
                if w is None:
                    continue
                if isinstance(w, tuple):
                    if w[0] == "a":
                        self.set(w[1], ("a", w[2]))
                        continue
                    if w[1] not in TRAPS:
                        raise Unknown(f"a jump to {w[1]}")
                    self.emit(f"call void @{TRAPS[w[1]]}() noreturn")
                    self.emit("unreachable")
                    done = True
                    break
                if w == 0xD63F0100:
                    self.call(w)
                elif w == 0x910003BF:
                    if words[at + 1:at + 3] != [0xA8C17BFD, 0xD65F03C0]:
                        raise Unknown("the end isn't known")
                    self.emit(f"ret i64 {self.text(8)}")
                    done = True
                    break
                elif target(w, at) is not None:
                    self.leave(live, after[s])
                    if w >> 26 == 0b000101:
                        self.emit(f"br label %b{target(w, at)}")
                    elif w >> 24 == 0x54:
                        c = self.condition(w & 15)
                        self.emit(f"br i1 {c}, label %b{target(w, at)}, label %b{at + 1}")
                    else:
                        raise Unknown(f"{w:#x}")
                    done = True
                else:
                    self.one(w, at)
            if not done:
                if not after[s]:
                    self.emit("unreachable")
                else:
                    self.leave(live, after[s])
                    self.emit(f"br label %b{after[s][0]}")
            if self.out[-1].strip() != "unreachable" and not self.out[-1].startswith("  ret"):
                for t in after[s]:
                    if t >= end:
                        raise Unknown("a jump past the end")
                    reached.add(t)
                    if t <= s:
                        back.add(t)
                    else:
                        old = flag_at.get(t)
                        flag_at[t] = (self.flag if old is None or old[0] == self.flag else None,)
        if back & self.flags_read:
            raise Unknown("a loop starts with flags from before")
        for s in order:
            if s in reached and f"b{s}:" not in self.labels():
                raise Unknown("a block is only reached from later on")
        return self.finish(first)

    def labels(self):
        if not hasattr(self, "known_labels") or self.known_labels[0] != len(self.out):
            self.known_labels = len(self.out), {l for l in self.out if l.endswith(":")}
        return self.known_labels[1]

    stored = frozenset(range(29))

    def leave(self, live, after):
        """Puts the registers that a following block reads into their slots."""
        for r in sorted(set().union(*(live.get(t, set()) for t in after)) if after else ()):
            if r in self.regs and self.regs[r][0] != "u":
                self.emit(f"store i64 {self.value(self.regs[r])}, ptr %x{r}")

    def finish(self, first):
        name = self.module.symbol(self.item)
        parameters = [f"i64 %a{i}" for i in range(6)] + ["i64 %a7", "i64 %limit"] + [f"i64 %s{i}" for i in range(self.stacked)]
        text = "\n".join(self.out)
        head = [f"define internal fastcc i64 {name}({', '.join(parameters)}) #0 {{", "entry:"]
        for i, (low, high) in enumerate(self.objects):
            if f"%o{i}" in text or low == 16:
                head.append(f"  %o{i} = alloca [{high - low} x i8], align 16")
        for r in range(29):
            if f"ptr %x{r}\n" in text or text.endswith(f"ptr %x{r}"):
                head.append(f"  %x{r} = alloca i64")
        for at in sorted(self.slots):
            head.append(f"  %t{at} = alloca i64")
        for flag, kind in (("a", "i64"), ("b", "i64"), ("c", "i1")):
            if f"%flag_{flag}" in text:
                head.append(f"  %flag_{flag} = alloca {kind}")
        for i, (low, high) in enumerate(self.objects):
            if low == 16:
                for k in range(self.stacked):
                    head.append(f"  %p{k} = getelementptr i8, ptr %o{i}, i64 {8 * k}")
                    head.append(f"  store i64 %s{k}, ptr %p{k}")
        # A function that calls none stays within a page or so of the last check.
        if "call fastcc" in text or self.size > 8192:
            head += ["  %sp = call i64 @llvm.read_register.i64(metadata !0)", f"  %low = sub i64 %sp, {self.size}",
                     "  %fits = icmp sge i64 %low, %limit", f"  br i1 %fits, label %b{first}, label %overflow, !prof !1",
                     "overflow:", "  call void @trap_overflow() noreturn", "  unreachable"]
        else:
            head.append(f"  br label %b{first}")
        return "\n".join(head) + "\n" + text + "\n}\n"


class Module:
    def __init__(self, items, exports, imports, pages):
        self.items, self.exports, self.pages = items, exports, pages
        self.foreign = {item: (name, signature) for name, item, signature in imports}
        self.functions = {}
        for item, (kind, _, body) in items.items():
            if kind == "code":
                self.functions[item] = next(int(line[2:]) for line in body if line.startswith("a "))
        for item, (_, signature) in self.foreign.items():
            self.functions[item] = len((signature or "iiiiii>i").partition(">")[0])
        for item, (kind, _, _) in items.items():
            if kind == "missing":
                self.functions[item] = 6

    def symbol(self, item):
        return "@" + TRAPS[item] if item in TRAPS else quoted(item)

    def data(self, item, kind, align, body):
        types, values = [], []
        for line in body:
            what, _, rest = line.partition(" ")
            if what == "b":
                numbers = bytes(map(int, rest.split()))
                types.append(f"[{len(numbers)} x i8]")
                values.append(f"[{len(numbers)} x i8] c\"" + "".join(f"\\{b:02X}" for b in numbers) + '"')
            elif what == "z":
                types.append(f"[{rest} x i8]")
                values.append(f"[{rest} x i8] zeroinitializer")
            else:
                addend, other = rest.split(" ", 1)
                types.append("ptr")
                at = self.symbol(other)
                values.append(f"ptr {at}" if addend == "0" else f"ptr getelementptr (i8, ptr {at}, i64 {addend})")
        how = "global" if kind == "data" else "constant"
        if not types:
            return f"{self.symbol(item)} = internal {how} [0 x i8] zeroinitializer, align {align}\n"
        return f"{self.symbol(item)} = internal {how} <{{ {', '.join(types)} }}> <{{ {', '.join(values)} }}>, align {align}\n"

    def entry(self, name, item, signature):
        """What C calls."""
        arguments, _, result = (signature or "iiiiii>i").partition(">")
        kinds = [FLOATS.get(k, "i64") for k in arguments]
        lines = [f"define {FLOATS.get(result, 'i64')} @{name}({', '.join(f'{k} %c{i}' for i, k in enumerate(kinds))}) #0 {{"]
        values = []
        for i, k in enumerate(kinds):
            if k == "double":
                lines.append(f"  %i{i} = bitcast double %c{i} to i64")
            elif k == "float":
                lines += [f"  %h{i} = bitcast float %c{i} to i32", f"  %i{i} = zext i32 %h{i} to i64"]
            values.append(f"%c{i}" if k == "i64" else f"%i{i}")
        lines += ["  %sp = call i64 @llvm.read_register.i64(metadata !0)", f"  %limit = sub i64 %sp, {self.pages * 4096}"]
        count = self.functions[item]
        values = (values + ["undef"] * 6)[:max(len(values), 6)] + ["undef"] * max(count - len(values), 0)
        first = [f"i64 {v}" for v in values[:6]] + ["i64 undef", "i64 %limit"] + [f"i64 {v}" for v in values[6:max(count, 6)]]
        lines.append(f"  %r = call fastcc i64 {self.symbol(item)}({', '.join(first)})")
        return "\n".join(lines + self.back("%r", result)) + "\n}\n"

    @staticmethod
    def back(value, result):
        if result == "d":
            return [f"  %back = bitcast i64 {value} to double", "  ret double %back"]
        if result == "s":
            return [f"  %half = trunc i64 {value} to i32", "  %back = bitcast i32 %half to float", "  ret float %back"]
        return [f"  ret i64 {value}"]

    def leaving(self, item, name, signature):
        """What Rattle calls for a function of C's."""
        arguments, _, result = (signature or "iiiiii>i").partition(">")
        kinds = [FLOATS.get(k, "i64") for k in arguments]
        names = [f"%a{i}" if i < 6 else f"%s{i - 6}" for i in range(len(kinds))]
        parameters = [f"i64 %a{i}" for i in range(6)] + ["i64 %a7", "i64 %limit"] + [f"i64 %s{i}" for i in range(len(kinds) - 6)]
        lines = [f"define internal fastcc i64 {self.symbol(item)}({', '.join(parameters)}) #1 {{"]
        passed = []
        for i, (k, n) in enumerate(zip(kinds, names)):
            if k == "double":
                lines.append(f"  %c{i} = bitcast i64 {n} to double")
            elif k == "float":
                lines += [f"  %h{i} = trunc i64 {n} to i32", f"  %c{i} = bitcast i32 %h{i} to float"]
            passed.append(f"{k} {n if k == 'i64' else f'%c{i}'}")
        back = FLOATS.get(result, "i64")
        lines.append(f"  %r = call {back} @{name}({', '.join(passed)})")
        if result == "d":
            lines += ["  %back = bitcast double %r to i64", "  ret i64 %back"]
        elif result == "s":
            lines += ["  %half = bitcast float %r to i32", "  %back = zext i32 %half to i64", "  ret i64 %back"]
        else:
            lines.append("  ret i64 %r")
        declared = f"declare {back} @{name}({', '.join(kinds)}) nounwind\n"
        return declared + "\n".join(lines) + "\n}\n"

    def text(self):
        parts = ['target triple = "arm64-apple-macosx27.0.0"\n']
        for trap, code in (("trap_overflow", 0xB0F), ("trap_panic", 0xDEA), ("trap_system", 0x5C)):
            parts.append(f'define internal void @{trap}() noinline cold noreturn nounwind {{\n  call void asm sideeffect "brk #{code:#x}", ""()\n  unreachable\n}}\n')
        failed = []
        for item, (kind, align, body) in self.items.items():
            if kind == "code":
                try:
                    parts.append(Function(self, item, body).compile())
                except Unknown as why:
                    failed.append(f"{item}: {why}")
            elif kind == "missing":
                parameters = ", ".join(f"i64 %a{i}" for i in range(8))
                parts.append(f"define internal fastcc i64 {self.symbol(item)}({parameters}) #0 {{\n  call void @trap_overflow() noreturn\n  unreachable\n}}\n")
            else:
                parts.append(self.data(item, kind, align, body))
        if failed:
            sys.exit("error: optimize.py doesn't know this code:\n" + "\n".join(failed[:40]) + f"\n{len(failed)} functions")
        parts += [self.entry(*export) for export in self.exports]
        written = "".join(parts)
        parts += [self.leaving(item, *it) for item, it in self.foreign.items() if self.symbol(item) in written]
        parts.append("declare i64 @llvm.read_register.i64(metadata)\ndeclare i64 @llvm.ctlz.i64(i64, i1)\n"
                     "declare i64 @llvm.bitreverse.i64(i64)\ndeclare <8 x i8> @llvm.ctpop.v8i8(<8 x i8>)\n"
                     "declare i8 @llvm.vector.reduce.add.v8i8(<8 x i8>)\n"
                     f"attributes #0 = {{ {ATTRIBUTES} }}\nattributes #1 = {{ alwaysinline {ATTRIBUTES} }}\n"
                     '!0 = !{!"sp"}\n!1 = !{!"branch_weights", i32 100000, i32 1}\n')
        return "".join(parts)


def optimized(items, exports, imports, pages):
    """The program as LLVM IR. The arguments are what `assemble.py` has."""
    return Module(items, exports, imports, pages).text()


if __name__ == "__main__":
    import json
    kept = json.load(open(sys.argv[1]))
    open(sys.argv[2], "w").write(optimized(kept["items"], kept["exports"], kept["imports"], int(sys.argv[3])))
