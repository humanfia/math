# `rmorleysmith/fugue-formal` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`rmorleysmith/fugue-formal`](https://github.com/rmorleysmith/fugue-formal/tree/16ea63e289ae37e218b39e33d425df2358c52c51) (commit `16ea63e289ae`) from Lean `v4.34.1` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`rmorleysmith/fugue-formal`](https://github.com/rmorleysmith/fugue-formal) @ `16ea63e289ae37e218b39e33d425df2358c52c51`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.34.1`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `40` `.lean` files (`10` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `39` Stock Lean 4 module(s), `39` `nanoda`-checked module(s) (`gate = clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
