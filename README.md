# Mast's fork of Rattle

**The compiler that builds the core of [Mast](https://github.com/metalsharp/mast), which runs Windows programs on Apple silicon Macs.**

[Rattle](https://github.com/anthropics/rattle) is a language like Rust, with contracts and proofs, by Anthropic. It compiles for Linux on x86-64.
This fork makes it compile for **macOS on Apple silicon**, and adds a **model of the arm64 processor** that Mast's translator is checked against.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/overview-dark.svg">
  <img src="assets/overview-light.svg" width="100%" alt="How Mast's core becomes a part of mast.framework. First, Mast's core, written in Rattle: cpu, the translator from x86 to arm64, and runtime, the loader and the Windows API. Second, this fork: Rattle's front end reads the sources, the arm64 backend writes the machine code, the optimizer hands it to clang, and an object file comes out. Third, mast.framework: libmast.dylib is that object with Mast's native code, and runs the Windows program. Beside it all is arm64-model, which says what 906 instructions do.">
</picture>

> [!IMPORTANT]
> **This fork is in early development, and Rattle is a research preview.** What the arm64 backend makes is tested. Rattle's own proofs are about its
> x86-64 programs for Linux.

## What it does for Mast

- **Compiles the translator**, which turns a Windows program's x86 code into arm64 while it runs.
- **Compiles the loader and the Windows API**, more than 10,000 functions. With the translator that is some 215,000 lines of Rattle, a part of them
  made by Mast's tools.
- **Says what the processor does**, so that the code which the translator writes can be compared with it, and partly proved.

## What it adds to Rattle

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/added-dark.svg">
  <img src="assets/added-light.svg" width="100%" alt="What Mast adds to Rattle. It makes programs for macOS on Apple silicon beside Linux on x86-64. Its result is an object file that C code links and calls, beside whole programs. Clang optimizes the arm64 code. There is a model of arm64 beside that of x86-64, and of what threads see of each other's memory on it.">
</picture>

| Part | Where | More |
| --- | --- | --- |
| **The arm64 backend** and its optimizer | `rattle/bootstrap/arm64` | [The backend](docs/backend.md) |
| **The arm64 model**, its tests on the processor and against Arm's specification | `arm64-model` | [The model](docs/model.md) |
| **The target `arm64-macos`**, and a stop at the first function that is skipped | `rattle/reference/stage0` | [Building](docs/building.md) |
| **AnTT's cache on macOS**, which knows the program by its Mach-O UUID | `antt/crates/antt-elab/src/artifact.rs` | |
| **Homebrew's bash** for two scripts | `generate.sh` in both `mounts` folders | |

Everything else is Rattle as it was published, at commit `3237c1496`.

## Use it

It comes with Mast, as the folder `src/mast-rattle`:

```sh
git clone --recurse-submodules https://github.com/metalsharp/mast
cd mast
tools/build-antt.sh                    # Rattle's checker, once: 6 minutes
api-layer/build.sh api-layer/numbers   # compiles a small crate to build/numbers.o
```

[Building](docs/building.md) has the rest: a crate of your own, times, and memory. [Building Mast](https://github.com/metalsharp/mast/blob/main/docs/technical.md)
has the whole framework.

## Pages

| | |
| --- | --- |
| [**The backend**](docs/backend.md) | From Rattle to arm64 code, how C and Rattle call each other, and how clang makes it fast |
| [**The model**](docs/model.md) | What an arm64 instruction does, in Lean, and the tests that it passed |
| [**Building**](docs/building.md) | Compile a crate, choose its settings, keep within the Mac's memory |
| [**Rattle's own README**](RATTLE.md) | The language, its proofs, its demos and what it builds on |
| [**The guide to Rattle**](rattle/docs/GUIDE.md) | How to write it |

## Take part

Problems and changes go to [Mast](https://github.com/metalsharp/mast/issues), whose [Contributing](https://github.com/metalsharp/mast/blob/main/CONTRIBUTING.md) says how.
The branch is `mast`.

## Licence

[Apache-2.0](LICENSE), like Rattle. Rattle is Copyright 2026 Anthropic PBC. Mast's additions are Copyright 2026 MetalSharp. [`NOTICE`](NOTICE) lists the work of others.
