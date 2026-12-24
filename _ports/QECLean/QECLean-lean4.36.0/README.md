# `QECLean/QECLean` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`QECLean/QECLean`](https://github.com/QECLean/QECLean/tree/564bf7e82822d45e53a7b612715851c761840bc9) (commit `564bf7e82822`) from Lean `v4.36.0-rc2` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`QECLean/QECLean`](https://github.com/QECLean/QECLean) @ `564bf7e82822d45e53a7b612715851c761840bc9`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.36.0-rc2`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `247` `.lean` files (`0` `.lean` files modified (config/toolchain bump only))
- **Dual-Kernel Verification**: `252` Stock Lean 4 module(s), `252` `nanoda`-checked module(s) (`gate = clean`)
- **Vendored Lean Dependencies (`_hmz_vendor/`)**: [`hanwenzhu/LeanArchitect`](https://github.com/hanwenzhu/LeanArchitect) @ `c948bae` (`Apache-2.0`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
