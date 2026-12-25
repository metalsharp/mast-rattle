# Working with this repository

This is [Mast](https://github.com/metalsharp/mast)'s fork of Rattle, on the branch `mast`. [README.md](README.md) says what it adds. For work on those parts read:

| To change | Read |
|---|---|
| The arm64 backend, `rattle/bootstrap/arm64` | [docs/backend.md](docs/backend.md) |
| The arm64 processor model, `arm64-model` | [docs/model.md](docs/model.md) |
| How a crate is compiled for macOS | [docs/building.md](docs/building.md) |

The pictures in `assets` are made by `tools/rattle-drawings.py` in Mast's repository.

## Rattle

Rattle is a Rust-like language whose contracts and proofs are written in AnTT, a proof assistant. Neither is Rust, Lean or Agda, so read the matching skill before you write any.

| To write | Read |
|---|---|
| Rattle code, contracts or proofs (`.rt` files, `specs/`, `proofs/`) | [skills/rattle/SKILL.md](skills/rattle/SKILL.md), then the one below |
| AnTT definitions or proofs (`.antt` files) | [skills/antt/SKILL.md](skills/antt/SKILL.md) |

The compiler has to be [built from source](rattle/README.md#building-from-source) first, which takes hours. Check for `rattle/build/rattle` before you start that.
