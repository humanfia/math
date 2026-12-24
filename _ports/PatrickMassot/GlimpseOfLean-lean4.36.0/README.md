# `PatrickMassot/GlimpseOfLean` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`PatrickMassot/GlimpseOfLean`](https://github.com/PatrickMassot/GlimpseOfLean/tree/7dc816910638406f4232d23977bbcc59a335393c) (commit `7dc816910638`) from Lean `v4.27.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`PatrickMassot/GlimpseOfLean`](https://github.com/PatrickMassot/GlimpseOfLean) @ `7dc816910638406f4232d23977bbcc59a335393c`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.27.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `28` `.lean` files (`3` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `17` Stock Lean 4 module(s), `17` `nanoda`-checked module(s) (`gate = verified_modulo_intended_holes`)
- **Benchmark / Hole Status**: All 17 library and solution modules pass Stock Lean 4 + NanoDa with zero holes; the 11 GlimpseOfLean/Exercises/* tutorial files preserve upstream exercise `sorry` placeholders.

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
