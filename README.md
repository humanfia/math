# humanfia/math

Machine-checked mathematical proofs formalized in Lean 4.

## Contents

### Erdős Problems (`erdos/`)

| Problem | Directory | Result | Toolchain | Verification |
|---|---|---|---|---|
| [Erdős Problem #197](erdos/erdos_197/README.md) | `erdos/erdos_197/` | Disproof: `ℕ` cannot be partitioned into two sets each admitting a permutation without monotone 3-term arithmetic progressions (`erdos_197` in `Challenge.lean` / `Solution.lean`). | Lean `v4.36.0` + Mathlib (`fc4f59e5`) | 323 `.lean` files, 0 `sorry`, 0 `native_decide`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), verified by both Lean 4 kernel and `nanoda`. |
| [Erdős Problem #352](erdos/erdos_352/README.md) | `erdos/erdos_352/` | Proof: there is an absolute constant $C > 0$ such that every measurable planar set $A \subseteq \mathbb{R}^2$ avoiding triangles of area $a > 0$ satisfies $|A| \le Ca$; in particular every measurable planar set of large enough measure contains a unit-area triangle. | Lean `v4.35.0-rc3` + Mathlib `v4.35.0-rc3` | 109 `.lean` files, 0 `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). |

### OpenAI Math Problems (`openai/`)

Eight Lean 4 formal proofs from our `hmzprover/lean-check-24` verified proof collection (all Lean `v4.35.0-rc3`):

| Problem | Directory | Lean Files |
|---|---|--:|
| OAI #074 — Kakeya Conjecture in 4 Dimensions | [`openai/oai_074_kakeya_four_dimensions/`](openai/oai_074_kakeya_four_dimensions/README.md) | 10,278 |
| OAI #078 — Bochner–Riesz Conjecture in $\mathbb{R}^3$ | [`openai/oai_078_bochner_riesz_three/`](openai/oai_078_bochner_riesz_three/README.md) | 3,413 |
| OAI #101 — Simplex Isotropic Constant | [`openai/oai_101_simplex_isotropic_constant/`](openai/oai_101_simplex_isotropic_constant/README.md) | 688 |
| OAI #259 — Group Without Fixed Price | [`openai/oai_259_group_without_fixed_price/`](openai/oai_259_group_without_fixed_price/README.md) | 302 |
| OAI #284 — Quartic Randomized vs. Quantum Query Separation | [`openai/oai_284_quartic_randomized_quantum_query/`](openai/oai_284_quartic_randomized_quantum_query/README.md) | 299 |
| OAI #304 — Hilbert–Smith Conjecture (Every Finite Dimension) | [`openai/oai_304_hilbert_smith/`](openai/oai_304_hilbert_smith/README.md) | 3,115 |
| OAI #332 — Metric Markov Cotype $L^1$ | [`openai/oai_332_metric_markov_cotype_l1/`](openai/oai_332_metric_markov_cotype_l1/README.md) | 17 |
| OAI #377 — $\infty$-Harmonic Functions $C^{1,\alpha}$ Regularity | [`openai/oai_377_infinity_harmonic_c1alpha/`](openai/oai_377_infinity_harmonic_c1alpha/README.md) | 259 |

### PutnamBench (`putnambench/`)

672 Lean files from the `Putnam-bench-verified/` folder of
[`humanfia-lab/putnam`](https://huggingface.co/datasets/humanfia-lab/putnam/tree/9d1ab43046b7f0671e3590b7451527d374bdf6ef/Putnam-bench-verified),
organized by year (1962–2025), with their original contents preserved.
Uses Lean `v4.27.0` and Mathlib `v4.27.0` (`a3a10db0`).
Two upstream files (`Putnam1974B1.lean` and `Putnam2013A5.lean`) contain `sorry`;
the source folder's name does not imply that every file is a complete proof.
See [the PutnamBench README](putnambench/README.md) for download reproduction,
integrity checks, and commands to check one or all files.

## Quick Verification

In any problem directory (`erdos/<problem>` or `openai/<problem>`):
```bash
lake exe cache get
lake build Solution   # or `lake build` for erdos_352
```

For an individual PutnamBench file (after installing Elan):

```bash
cd putnambench
lake exe cache get
lake env lean 1962/Putnam1962A1.lean
```
