# Mast's fork of Rattle

This is [Rattle](https://github.com/anthropics/rattle) at commit 3237c1496 with what Mast needs of it, under the same
licence, Apache-2.0. The branch is `mast`.

| What | Where | State |
| --- | --- | --- |
| A backend for arm64 macOS | `rattle/bootstrap/arm64` | Tested, not proved |
| A model of arm64 in user mode | `arm64-model` | Tested against an M6 and against Arm's specification, no theorem rests on it yet |
| Stage 0 with `TARGET=arm64-macos` | `rattle/reference/stage0` | Makes an object file that exports C functions |
| AnTT's cache on macOS | `antt/crates/antt-elab/src/artifact.rs` | It takes the program's identity from its Mach-O UUID |
| Scripts that find Homebrew's bash | `generate.sh` in both `mounts` folders | macOS has an older bash |

## The backend

It replaces the last steps of Rattle's small x86-64 backend, `rattle/bootstrap/backend`, and uses the rest of it as
it is: items, layouts, frames and statements. It prints assembly, which clang makes an object of. `TARGET=arm64-macos`
with a list of exports, `symbol path [signature]` on each line of the file `$EXPORTS`, gives each a function with C's
calling convention. `$IMPORTS` has the same for functions of the crate whose bodies C or assembly has: a call to one
goes to the symbol. In a signature each argument is a letter, `i` for a general register, `d` for a double and `s` for
a float, and the result follows `>`. A floating-point number is its bits in Rattle. Without one it is `iiiiii>i`.

- Code is position-independent, reads no table of the process, and calls no runtime. It never touches x18.
- The entry of each exported function sets the lowest address its stack may reach, 128 KB below. Deeper code stops
  the process with `brk #0xB0F`, and a panic with `brk #0xDEA`.
- Any thread may call, on any stack, also one that Rattle didn't make.
- Not there: thread locals, the routines that get memory from the system, and proofs.
- It has some float operations that the small x86-64 backend lacks: casts to and from integers and between `f32` and
  `f64`, which convert the value, square root, negation, absolute value and `mul_add`. What else that backend refuses, this one does too. The build names each function that
  isn't compiled, and fails if an exported one is among them. A call to another stops the process.
- Several crates build into one object, each line of the crates file naming those it uses after its root. The
  assembler finds only the last crate's functions, so a test of a crate is a second root of the same crate.
- The backend's own code is far from fast: each value goes through memory, and the smallest function is a call. Rattle's
  optimizing backend is x86-64 only. So `arm64/optimize.py` reads the words that the backend made, writes what they do
  as LLVM IR, and clang optimizes that. For this the backend also prints what lies together in each frame. Mast's
  translator became 25 times as fast, and its code a fourteenth of the size. It is tested, not proved: its docstring
  lists what it relies on, and code that it doesn't know stops the build. `RATTLE_OPTIMIZE=0` turns it off.
- The backend's output stays in WORK as `NAME.items`, so that a failure after it doesn't cost its minutes again.
- A system call of Linux's, which `core` makes to print why it panics, stops the process: macOS doesn't have them.
- antt's `--process-memory` works on Linux only. Translating a batch of a large crate takes up to 7.5 GB, so stage0.sh
  takes the number of those at once from `MIR_JOBS`. Eight of them have brought down a Mac of 16 GB.
- Without it, `arm64/forward.py` takes the worst of it away: in each straight run of code, a load of a slot of the frame whose
  value a register still holds becomes a move, in place, so that no branch moves. It forwards about a quarter of the
  loads of 64 bits, and makes Mast's API calls a quarter faster. It is tested, not proved; its docstring lists what
  it assumes. `RATTLE_FORWARD=0` turns it off.

## The model

`arm64-model/lean` says what each instruction does, in Lean, and `arm64-model/hardware` runs the same on a processor.

| Module | What it says |
| --- | --- |
| `State` | Registers, flags, floating-point control and status, and x86's PF and AF in Apple's x86 mode |
| `Syntax`, `Decode` | The instructions, and which words they are |
| `Integer`, `Float`, `Vector` | What they compute. `Float` follows Rattle's own model of IEEE 754 for x86-64 |
| `Exec` | What an instruction does to a thread's state: `step` |
| `Concurrency` | What threads may see of each other's writes: Arm's axioms, and one rule more for the x86 mode |

It has the integer, floating-point, vector, AES and atomic instructions of Armv8.4 in user mode, with Apple's
alternate floating point. Its encodings agree with Arm's machine-readable specification, for all 2^32 words,
and with LLVM's tables. Arm's open package doesn't say what an instruction does. That part was written from public
knowledge of the architecture, and then compared with an M6 and with the Sail model of Armv9.4-A, which was
translated from Arm's own specification. All 906 of the model's instructions agree with it, on random operands.
That is a test and no proof: a case that no test reaches may still be wrong.

## Arm's specification as a program

`SPEC=1 arm64-model/check.sh` runs the same tests with the Sail model in the processor's place. `sail.sh` builds it
from the C that its authors made with Sail, `sail/sail.h` has the functions that this C needs, on GMP, and
`sail/execute.c` gives it memory and the state of each test. An instruction is fetched from memory in user mode,
through page tables, and an exception goes to EL1, all by the specification's own rules. Three things are changed:

- The monitor of exclusive loads, which the specification leaves to who uses it, is in `execute.c`. It is the model's
  own rule: the same address and size.
- One assertion is taken out. The C is older than the Sail source beside it, and refuses `addv` of bytes, which the
  source allows.
- A value that the specification leaves open is zero, or chance with `SAIL_UNDEFINED=1`. The results are the same.

It says nothing of what one thread sees of another's writes, which `litmus.sh` tests, nor of Apple's x86 mode.

Not in it: half precision in vectors, SHA, the estimates `frecpe` and `frsqrte` and their steps, SME, pointer
authentication, memory tags, hardware counters, and accesses of different sizes that overlap between threads.

```sh
arm64-model/check.sh all 4000000   # instructions, against this processor
SPEC=1 arm64-model/check.sh all 4000000              # and against Arm's specification
SPEC=1 arm64-model/encodings.py --tested 4000000 1   # the same, and names each instruction that no test tried
arm64-model/encodings.py           # encodings, against Arm's specification: 10 minutes, or --quick
arm64-model/names.py               # encodings, against LLVM's disassembler (brew install llvm)
arm64-model/litmus.sh              # memory between threads; with IDENTITY and PROFILE, the x86 mode too
```

`encodings.py` reads Arm's package, 215 MB under the BSD 3-clause licence, from `$ARM_SPEC` or from Mast's
`build/arm-spec/aarchmrs`:

```sh
git clone --depth 1 https://kernel.googlesource.com/pub/scm/linux/kernel/git/maz/AARCHMRS aarchmrs
```

`sail.sh` reads the Sail model, 404 MB under the BSD 3-clause Clear licence, from `$SAIL_ARM` or from Mast's
`build/sail-arm/src`. It needs GMP (`brew install gmp`), and a minute the first time:

```sh
git clone --depth 1 https://github.com/rems-project/sail-arm src
```

Neither is a part of this repository, and nothing of Mast's that runs has any of it.
