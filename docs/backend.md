<sub>[Mast's fork of Rattle](../README.md) / The backend</sub>

# The arm64 backend

**It turns Rattle into an object file for Apple silicon, with functions that C can call.** Mast's translator and its Windows API are made by it.
It is in `rattle/bootstrap/arm64`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/backend-dark.svg">
  <img src="../assets/backend-light.svg" width="100%" alt="From Rattle's sources to an arm64 object file, in four parts. Read: Rattle's front end takes the sources to names, types and MIR. Write: the backend, in AnTT, makes layouts and frames, then arm64 instructions of each statement. Speed up: optimize.py reads the words back, says what they do as LLVM IR, and clang finds a faster way. Join: assemble.py adds exports and imports and writes the object file.">
</picture>

## How it works

It takes the place of the last steps of Rattle's small x86-64 backend, `rattle/bootstrap/backend`, and shares the rest with it: items, layouts,
frames and statements.

- **The code is position-independent.** It keeps away from x18, which belongs to macOS.
- **It needs no runtime of its own.** What it wants from the Mac comes through imports.
- **Any thread may call it**, on any stack.
- **Floating point**: square root, negation, absolute value, `mul_add`, and casts between integers, `f32` and `f64`, in addition to what the small x86-64 backend has.

## Calls between C and Rattle

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/calls-dark.svg">
  <img src="../assets/calls-light.svg" width="100%" alt="Calls between C and Rattle. C or assembly calls an entry, which is made for each line of exports and notes how deep the stack may go. Rattle's function runs with its arguments. Where it needs the Mac, it calls an import's entry, and C is called again. A stack that gets too deep stops the process with brk 0xB0F, a panic with brk 0xDEA.">
</picture>

Two files beside a crate name what goes across. Each line has `symbol path [signature]`:

```text
n_add numbers::add
n_mixed numbers::mixed idsiidiiii>d
```

| File | Has |
| --- | --- |
| `exports` | Functions of the crate, for C |
| `imports` | Functions of the crate whose body C or assembly has |

In a signature each argument is a letter, and the result follows `>`. Without one it is `iiiiii>i`.

| Letter | Register |
| --- | --- |
| `i` | A general one |
| `d` | A double. Rattle has its bits |
| `s` | A float. Rattle has its bits |

An export notes the lowest address that its stack may reach: 128 KB below, or `RATTLE_STACK_PAGES` times 4 KB. Mast sets it to 4 MB.

## How it gets fast

The backend keeps every value in memory and makes a call for the smallest function. **`optimize.py`** reads its instructions, one function at a time, and
writes what they do as LLVM IR. clang then finds a faster way to do the same. Mast's translator became **25 times as fast**, and its code **a fourteenth
of the size**.

- It keeps the order of atomic operations and of calls to C.
- It keeps the very floating-point instructions that the backend chose, so that the bits of a NaN stay as they were.
- An instruction that it doesn't know stops the build.

`RATTLE_OPTIMIZE=0` leaves it out. Then **`forward.py`** takes away the loads whose value a register still has, about a quarter of all of 64 bits.
`RATTLE_FORWARD=0` leaves that out too.

The heads of both files list what they rely on.

## What to know

- **Tested, by everything that Mast tests.** Rattle's proofs cover its x86-64 backends.
- **Threads' own variables and memory from the system** come from C, through imports.
- **Every function that isn't compiled is named**, and the build fails if it is an exported one. Mast's builds fail at any function of its own that is skipped.
- **A system call of Linux's**, which Rattle's `core` makes to print why it panics, stops the process.
- **Several crates** can be built into one object. The functions in `exports` are the last crate's.


---

← [Overview](../README.md) · Next: [The model](model.md) →
