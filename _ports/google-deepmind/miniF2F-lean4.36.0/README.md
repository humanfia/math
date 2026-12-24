# `google-deepmind/miniF2F` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`google-deepmind/miniF2F`](https://github.com/google-deepmind/miniF2F/tree/f0a20e14c1eeccd859d51bb4c2b3ee487889c303) (commit `f0a20e14c1ee`) from Lean `v4.27.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`google-deepmind/miniF2F`](https://github.com/google-deepmind/miniF2F) @ `f0a20e14c1eeccd859d51bb4c2b3ee487889c303`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.27.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `3` `.lean` files (`1` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `4` Stock Lean 4 module(s), `4` `nanoda`-checked module(s) (`gate = verified_modulo_intended_holes`)
- **Benchmark / Hole Status**: All non-hole benchmark solution/infrastructure modules pass Stock Lean 4 + NanoDa; MiniF2F/Test.lean and MiniF2F/Valid.lean preserve upstream benchmark `sorry` problem stubs.
- **Vendored Lean Dependencies (`_hmz_vendor/`)**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) @ `f564f8d` (`Apache-2.0`)

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
