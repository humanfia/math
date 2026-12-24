# `leanprover/Pantograph` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`leanprover/Pantograph`](https://github.com/leanprover/Pantograph/tree/6479c9bb8ce67e94b24ffba57f59633b3da9b344) (commit `6479c9bb8ce6`) from Lean `v4.35.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`leanprover/Pantograph`](https://github.com/leanprover/Pantograph) @ `6479c9bb8ce67e94b24ffba57f59633b3da9b344`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.35.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `40` `.lean` files (`3` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `49` Stock Lean 4 module(s), `49` `nanoda`-checked module(s) (`gate = clean`)
- **Vendored Lean Dependencies (`_hmz_vendor/`)**: [`argumentcomputer/LSpec`](https://github.com/argumentcomputer/LSpec) @ `3e23a4a` (`MIT`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
