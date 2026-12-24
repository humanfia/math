# `rahul3613/ProofNet-lean4` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`rahul3613/ProofNet-lean4`](https://github.com/rahul3613/ProofNet-lean4/tree/6deae98b38954dadf732746d023e8be65c56f246) (commit `6deae98b3895`) from Lean `v4.20.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`rahul3613/ProofNet-lean4`](https://github.com/rahul3613/ProofNet-lean4) @ `6deae98b38954dadf732746d023e8be65c56f246`
- **License**: `MIT` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.20.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `12` `.lean` files (`0` `.lean` files modified (config/toolchain bump only))
- **Dual-Kernel Verification**: `1` Stock Lean 4 module(s), `1` `nanoda`-checked module(s) (`gate = clean`)
- **Benchmark / Hole Status**: ProofNetLean4.lean passes Stock Lean 4 + NanoDa cleanly; ProofNet/* files preserve upstream ProofNet benchmark theorem declarations (`sorry` stubs).

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
