# `mortarsanjaya/IMOSLLean4` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`mortarsanjaya/IMOSLLean4`](https://github.com/mortarsanjaya/IMOSLLean4/tree/883b0326e585ac9a2148e5d67a4c335bb4f798be) (commit `883b0326e585`) from Lean `v4.35.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`mortarsanjaya/IMOSLLean4`](https://github.com/mortarsanjaya/IMOSLLean4) @ `883b0326e585ac9a2148e5d67a4c335bb4f798be`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.35.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `229` `.lean` files (`14` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `229` Stock Lean 4 module(s), `229` `nanoda`-checked module(s) (`gate = clean`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
