<sub>[Mast's fork of Rattle](../README.md) / Building</sub>

# Building

**One command compiles a crate to an object file.** The first one takes some minutes, as it compiles Rattle's `core` too. The commands here are run from
[Mast's repository](https://github.com/metalsharp/mast), which has this one in `src/mast-rattle`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/building-dark.svg">
  <img src="../assets/building-light.svg" width="100%" alt="What a build does. Once, in about 6 minutes: Rust compiles antt, Rattle's checker, which runs all that follows. Once for core, in about 5 minutes: Rattle's core library is read, named and translated, and kept. For each crate, a minute for a small one and about 50 for Mast's core: the crate is compiled in batches, as many at once as the memory holds, to an object file in build.">
</picture>

## What it needs

An Apple silicon Mac with Xcode's command-line tools, [Rust](https://rustup.rs), and these of Homebrew:

```sh
brew install bash coreutils findutils gawk gnu-sed grep
```

## Compile a crate

```sh
tools/build-antt.sh                    # once
api-layer/build.sh api-layer/numbers   # makes build/numbers.o
```

A crate is a folder with these:

| File | Has |
| --- | --- |
| `crates` | A line for each crate: its name, its root file, and the crates that it uses. The first is `core`, the last your own |
| `exports` | What C may call: [how it is written](backend.md#calls-between-c-and-rattle) |
| `imports` | What C has. It may be left out |
| `src/lib.rt` | The code. [The guide](../rattle/docs/GUIDE.md) says how it is written |

`api-layer/numbers` is a small one to copy.

## Settings

| Variable | Means | Mast's |
| --- | --- | --- |
| `JOBS` | How much runs at once | 4 |
| `MIR_JOBS` | How many batches are translated at once | One for each 12 GB of memory |
| `RATTLE_ARM64_BATCH` | Functions in each run of the backend | 120 |
| `RATTLE_STACK_PAGES` | The stack that a call from C may use, in 4 KB | 1024 |
| `RATTLE_STOP_ON_SKIP` | Stops before the code is made, when a function whose path begins like this was skipped | The crate |
| `RATTLE_OPTIMIZE`, `RATTLE_FORWARD` | 0 leaves [these steps](backend.md#how-it-gets-fast) out | 1 |
| `KEEP=1` | Goes on with a build that was stopped | |

> [!WARNING]
> **Mind the memory.** One batch of a large crate takes up to 7.5 GB. Eight at once brought down a Mac with 16 GB, so raise `MIR_JOBS` with care.

The backend's output stays in the build's folder as `NAME.items`, so a failure after it is quick to try again.

## Without Mast

`rattle/reference/stage0/stage0.sh` is what `api-layer/build.sh` calls:

```sh
TARGET=arm64-macos EXPORTS=exports IMPORTS=imports ANTT=path/to/antt \
  rattle/reference/stage0/stage0.sh --unproved crates output.o
```

`--unproved` says that the contracts in the crate aren't checked on this way. Rattle's own compiler checks them, for Linux: [its README](../RATTLE.md).


---

← [The model](model.md) · [Overview](../README.md)
