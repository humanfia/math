# `vltanh/lean4-fixed-point` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`vltanh/lean4-fixed-point`](https://github.com/vltanh/lean4-fixed-point/tree/5f650f00b1db63837a452696331a98ca886b94a8) (commit `5f650f00b1db`) from Lean `v4.36.0-rc2` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`vltanh/lean4-fixed-point`](https://github.com/vltanh/lean4-fixed-point) @ `5f650f00b1db63837a452696331a98ca886b94a8`
- **License**: `Apache-2.0` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.36.0-rc2`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `26` `.lean` files (`0` `.lean` files modified (config/toolchain bump only))
- **Dual-Kernel Verification**: `25` Stock Lean 4 module(s), `25` `nanoda`-checked module(s) (`gate = audited_intended_holes`)
- **Benchmark / Hole Status**: All 25 proof and solution modules (`FixedPoint` and `FixedPointSolution`) pass Stock Lean 4 + NanoDa with zero holes; `FixedPointChallenge.lean` preserves its upstream challenge `sorry` placeholder.

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
