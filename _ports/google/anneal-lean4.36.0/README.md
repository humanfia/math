# `google/anneal` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`google/anneal`](https://github.com/google/anneal/tree/694bbfacf0d2e21181de4801a125525951070bff/trusted/lean) (commit `694bbfacf0d2`) from Lean `v4.35.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`google/anneal`](https://github.com/google/anneal) @ `694bbfacf0d2e21181de4801a125525951070bff` (`trusted/lean`)
- **License**: `BSD-2-Clause OR Apache-2.0 OR MIT` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.35.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `36` `.lean` files (`0` `.lean` files modified (config/toolchain bump only))
- **Dual-Kernel Verification**: `36` Stock Lean 4 module(s), `36` `nanoda`-checked module(s) (`gate = already_clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
