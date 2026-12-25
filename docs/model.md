<sub>[Mast's fork of Rattle](../README.md) / The model</sub>

# The arm64 model

**It says in Lean what 906 instructions of an arm64 processor do**, and what threads see of each other's memory. Mast's translator writes such
instructions, so its code can be compared with the model, and a part of it is proved. The model is in `arm64-model`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/model-dark.svg">
  <img src="../assets/model-light.svg" width="100%" alt="The arm64 model has 906 instructions, written in Lean by hand. It was compared with an M6, by 30 million random instructions; with LLVM's disassembler, by 2.4 million random words; with Arm's specification, for all instruction words; and with the Sail model, by 20 million random instructions. Between threads, 61 programs ran 250 million times in each mode of an M6, and the model allows every outcome. Mast's translator uses it: a proof covers 4,672 forms of the code that it writes.">
</picture>

## What is in it

| Module | What it says |
| --- | --- |
| `State` | Registers, flags, floating-point control and status, and x86's PF and AF in Apple's x86 mode |
| `Syntax`, `Decode` | The instructions, and which words they are |
| `Integer`, `Float`, `Vector` | What they compute. `Float` follows Rattle's own model of IEEE 754 for x86-64 |
| `Exec` | What an instruction does to a thread's state: `step` |
| `Concurrency` | What threads may see of each other's writes: Arm's axioms, and one rule more for the x86 mode |

These are the integer, floating-point, vector, AES and atomic instructions of Armv8.4 in user mode, with Apple's alternate floating point.
Open are half precision in vectors, SHA, the estimates `frecpe` and `frsqrte` and their steps, SME, pointer authentication, memory tags, hardware
counters, and accesses of different sizes that overlap between threads.

## What Mast does with it

**[A theorem](https://github.com/metalsharp/mast/blob/main/docs/specification.md#the-simulation-theorem)** in Mast's `cpu/proof` puts this model beside
Rattle's x86 model: `add`, `or`, `and`, `sub`, `xor`, `cmp`, `mov`, `test` and `xchg` between registers, `neg` and `not`, in 32 and 64 bits, and any
straight run of them, do in arm64 what they do in x86. Mast's other instructions are tested.

## What it was compared with

| With | Result |
| --- | --- |
| An M6 | 30,000,000 random instructions, and 4,000,000 in the x86 mode: every one that the model has gave the same |
| The M6, with several threads | 61 programs, 250 million runs in each mode: the model allows every outcome |
| LLVM's disassembler | 2,400,000 random words: the same registers and constants for all that the model knows |
| Arm's machine-readable specification | All 2³² instruction words: each that the model has is one that Arm gives to an instruction |
| The Sail model of Armv9.4-A | 20,000,000 random instructions: the same results |

The model was written from public knowledge of the architecture, and these are tests: a case that no test reached may still differ.

## Run the tests

From this folder's top. They need Lean's `elan`, and Xcode's command-line tools:

```sh
arm64-model/check.sh all 4000000          # instructions, against this processor
SPEC=1 arm64-model/check.sh all 4000000   # against Arm's specification, as a program
arm64-model/encodings.py --quick          # encodings, against Arm's specification. Without --quick all: 10 minutes
arm64-model/names.py                      # encodings, against LLVM's disassembler: brew install llvm
arm64-model/litmus.sh                     # memory between threads. With IDENTITY and PROFILE the x86 mode too
```

`SPEC=1 arm64-model/encodings.py --tested 4000000 1` names each instruction that no test tried.

<details>
<summary><b>Get the two specifications</b></summary>

They are read from outside this repository, and nothing of Mast's that runs has any of them.

| | Size, licence | Read from |
| --- | --- | --- |
| Arm's package | 215 MB, BSD 3-clause | `$ARM_SPEC`, or Mast's `build/arm-spec/aarchmrs` |
| The Sail model | 404 MB, BSD 3-clause Clear | `$SAIL_ARM`, or Mast's `build/sail-arm/src` |

```sh
git clone --depth 1 https://kernel.googlesource.com/pub/scm/linux/kernel/git/maz/AARCHMRS aarchmrs
git clone --depth 1 https://github.com/rems-project/sail-arm src
```

The Sail model needs GMP, `brew install gmp`, and a minute the first time.

</details>

<details>
<summary><b>How Arm's specification becomes a program</b></summary>

`sail.sh` builds it from the C that the Sail model's authors made. `sail/sail.h` has the functions that this C needs, on GMP, and `sail/execute.c` gives it
memory and the state of each test. An instruction is fetched from memory in user mode, through page tables, and an exception goes to EL1, all by the
specification's own rules. Three things are set here:

- **The monitor of exclusive loads**, which the specification leaves to who uses it, follows the model's own rule: the same address and size.
- **One assertion is taken out.** The C is older than the Sail source beside it, and refuses `addv` of bytes, which the source allows.
- **A value that the specification leaves open** is zero, or chance with `SAIL_UNDEFINED=1`. The results are the same.

Memory between threads is `litmus.sh`'s part, and Apple's x86 mode is tested on the processor.

</details>


---

← [The backend](backend.md) · [Overview](../README.md) · Next: [Building](building.md) →
