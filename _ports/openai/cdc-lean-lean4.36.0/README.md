# `openai/cdc-lean` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`openai/cdc-lean`](https://github.com/openai/cdc-lean/tree/577e9d9ea326d520f80672ee69b830bf1d513df5) (commit `577e9d9ea326`) from Lean `v4.31.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`openai/cdc-lean`](https://github.com/openai/cdc-lean) @ `577e9d9ea326d520f80672ee69b830bf1d513df5`
- **License**: **none** (upstream carries no license; see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.31.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `16` `.lean` files (`4` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `16` Stock Lean 4 module(s), `16` `nanoda`-checked module(s) (`gate = clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
