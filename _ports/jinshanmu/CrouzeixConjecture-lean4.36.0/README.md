# `jinshanmu/CrouzeixConjecture` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`jinshanmu/CrouzeixConjecture`](https://github.com/jinshanmu/CrouzeixConjecture/tree/f9d5c8d39bece41ceedf6346ef50ad1fb393260e/Lean) (commit `f9d5c8d39bec`) from Lean `v4.28.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`jinshanmu/CrouzeixConjecture`](https://github.com/jinshanmu/CrouzeixConjecture) @ `f9d5c8d39bece41ceedf6346ef50ad1fb393260e` (`Lean`)
- **License**: **none** (upstream carries no license; see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.28.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `81` `.lean` files (`33` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `81` Stock Lean 4 module(s), `81` `nanoda`-checked module(s) (`gate = clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
