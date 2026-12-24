# `RemyDegenne/testing-lower-bounds` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`RemyDegenne/testing-lower-bounds`](https://github.com/RemyDegenne/testing-lower-bounds/tree/6c303c98977be5a81e5a659823d83038d48a9a04) (commit `6c303c98977b`) from Lean `v4.35.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`RemyDegenne/testing-lower-bounds`](https://github.com/RemyDegenne/testing-lower-bounds) @ `6c303c98977be5a81e5a659823d83038d48a9a04`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.35.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `51` `.lean` files (`7` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `51` Stock Lean 4 module(s), `51` `nanoda`-checked module(s) (`gate = clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
