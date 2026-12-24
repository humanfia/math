# `ulfjack/ryu` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`ulfjack/ryu`](https://github.com/ulfjack/ryu/tree/4c0618b0e44f7ef027ebae05d2cc7812048f7c8f) (commit `4c0618b0e44f`) from Lean `v4.27.0-rc1` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`ulfjack/ryu`](https://github.com/ulfjack/ryu) @ `4c0618b0e44f7ef027ebae05d2cc7812048f7c8f`
- **License**: `Apache-2.0 OR BSL-1.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.27.0-rc1`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `4` `.lean` files (`1` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `4` Stock Lean 4 module(s), `4` `nanoda`-checked module(s) (`gate = clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
