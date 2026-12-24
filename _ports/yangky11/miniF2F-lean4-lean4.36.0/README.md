# `yangky11/miniF2F-lean4` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`yangky11/miniF2F-lean4`](https://github.com/yangky11/miniF2F-lean4/tree/5746b7d6c47855ce1294bed87329618ff7f1bc31) (commit `5746b7d6c478`) from Lean `v4.24.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`yangky11/miniF2F-lean4`](https://github.com/yangky11/miniF2F-lean4) @ `5746b7d6c47855ce1294bed87329618ff7f1bc31`
- **License**: `MIT` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.24.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `491` `.lean` files (`2` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `3` Stock Lean 4 module(s), `3` `nanoda`-checked module(s) (`gate = audited_intended_holes`)
- **Benchmark / Hole Status**: Non-hole infrastructure/example modules pass Stock Lean 4 + NanoDa; MiniF2F benchmark problem modules preserve upstream `sorry` problem stubs.

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
