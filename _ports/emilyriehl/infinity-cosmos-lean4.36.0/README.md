# `emilyriehl/infinity-cosmos` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`emilyriehl/infinity-cosmos`](https://github.com/emilyriehl/infinity-cosmos/tree/d5b7e3ca91c8fe51cacbdf580d7e39ead4945ec6) (commit `d5b7e3ca91c8`) from Lean `v4.34.0-rc1` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`emilyriehl/infinity-cosmos`](https://github.com/emilyriehl/infinity-cosmos) @ `d5b7e3ca91c8fe51cacbdf580d7e39ead4945ec6`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.34.0-rc1`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `32` `.lean` files (`10` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `41` Stock Lean 4 module(s), `41` `nanoda`-checked module(s) (`gate = clean`)
- **Vendored Lean Dependencies (`_hmz_vendor/`)**: [`hanwenzhu/LeanArchitect`](https://github.com/hanwenzhu/LeanArchitect) @ `78dd668` (`Apache-2.0`), [`PatrickMassot/checkdecls`](https://github.com/PatrickMassot/checkdecls) @ `3d42585` (`Apache-2.0`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
