# `NousResearch/math-and-science/exceptional_instanton_symbols/e6-su6-sp1-instanton-elliptic-complex` — Lean `v4.36.0` Port

> **Port Attribution Notice**: This directory is an automated `hmz-migrate` port of [`NousResearch/math-and-science`](https://github.com/NousResearch/math-and-science/tree/0cd09ee741e400dbb8fa2f08b53485259d3eca32/exceptional_instanton_symbols/lean/e6-su6-sp1-instanton-elliptic-complex) (commit `0cd09ee741e4`) from Lean `v4.35.0` to **Lean `v4.36.0`** (`Mathlib fc4f59e5`). All mathematical content and original formalizations belong to the upstream authors; **our contribution is solely the automated toolchain and Mathlib migration**, verified by both the Stock Lean 4 kernel and `nanoda`.

## Summary

- **Upstream Repository**: [`NousResearch/math-and-science`](https://github.com/NousResearch/math-and-science) @ `0cd09ee741e400dbb8fa2f08b53485259d3eca32` (`exceptional_instanton_symbols/lean/e6-su6-sp1-instanton-elliptic-complex`)
- **License**: `MIT` (see `LICENSE`)
- **Source Toolchain**: `leanprover/lean4:v4.35.0`
- **Target Toolchain**: `leanprover/lean4:v4.36.0` + `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Lean Sources**: `115` `.lean` files (`2` `.lean` file(s) updated by `hmz-migrate` (`0` manual `.lean` edits))
- **Dual-Kernel Verification**: `115` Stock Lean 4 module(s), `114` `nanoda`-checked module(s) (`gate = benchmark_complete`)
- **Benchmark / Hole Status**: Challenge.lean is the unchanged upstream problem statement with intentional benchmark holes; src/Main.lean and its 114 transitive proof modules contain zero holes.

See [`NOTICE`](NOTICE) and [`PROVENANCE.json`](PROVENANCE.json) for full provenance and per-file SHA-256 digests.

## Build

```bash
lake exe cache get
lake build
```
