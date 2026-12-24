# `trishullab/clever` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`trishullab/clever`](https://github.com/trishullab/clever/tree/8348039a7ff7730a126d761e71d0439735eeb3e2/src/lean4) (commit `8348039a7ff7`) from Lean `v4.27.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`trishullab/clever`](https://github.com/trishullab/clever) @ `8348039a7ff7730a126d761e71d0439735eeb3e2` (`src/lean4`)
- **License**: `MIT` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.27.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `168` `.lean` files (`125` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `4` Stock Lean 4 module(s), `4` `nanoda`-checked module(s) (`gate = verified_modulo_intended_holes`)
- **Benchmark / Hole Status**: All non-hole support/sample modules (`Imports/AllImports.lean` and solved `sample_examples/*`) pass Stock Lean 4 + NanoDa; `human_eval/*` files preserve upstream CLEVER benchmark `sorry` specification/proof stubs.

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
