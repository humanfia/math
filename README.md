# humanfia/math

Machine-checked mathematical proofs formalized in Lean 4.

## Contents

Every project is a directory `<source>/<project>-lean<version>`, the version being that of its `lean-toolchain`; ports of others' work are under `_ports/<source>/<project>-lean<version>`.

### Erdős Problems (`erdos/`)

| Problem | Directory | Result | Toolchain | Verification |
|---|---|---|---|---|
| [Erdős Problem #197](erdos/erdos_197-lean4.36.0/README.md) | `erdos/erdos_197-lean4.36.0/` | Disproof: `ℕ` cannot be partitioned into two sets each admitting a permutation without monotone 3-term arithmetic progressions (`erdos_197` in `Challenge.lean` / `Solution.lean`). | Lean `v4.36.0` + Mathlib (`fc4f59e5`) | 323 `.lean` files, 0 `sorry`, 0 `native_decide`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), verified by both Lean 4 kernel and `nanoda`. |
| [Erdős Problem #352](erdos/erdos_352-lean4.35.0-rc3/README.md) | `erdos/erdos_352-lean4.35.0-rc3/` | Proof: there is an absolute constant $C > 0$ such that every measurable planar set $A \subseteq \mathbb{R}^2$ avoiding triangles of area $a > 0$ satisfies $|A| \le Ca$; in particular every measurable planar set of large enough measure contains a unit-area triangle. | Lean `v4.35.0-rc3` + Mathlib `v4.35.0-rc3` | 109 `.lean` files, 0 `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). |

### Minimal Cones & Self-Shrinkers (`minimal-cone/`)

| Problem | Directory | Result | Toolchain | Verification |
|---|---|---|---|---|
| [Clifford Gaussian Self-Shrinking Disk & Spherical Minimal Hypersphere Return](minimal-cone/clifford_gaussian_return-lean4.36.0/README.md) | `minimal-cone/clifford_gaussian_return-lean4.36.0/` | Proof: a nonplanar $O(2)\times O(2)$-invariant self-shrinking disk in $\mathbb{R}^5$ is the smooth local limit, in rescaled coordinates, of non-equatorial minimal hyperspheres $S^{k+3} \subset S^{k+4}$ for all sufficiently large $k$, with convergence of normalized areas ([PDF](minimal-cone/clifford_gaussian_return-lean4.36.0/Clifford_Gaussian_Return.pdf), [中文 PDF](minimal-cone/clifford_gaussian_return-lean4.36.0/Clifford_Gaussian_Return_ZH.pdf)). | Lean `v4.36.0` + Mathlib (`fc4f59e5`) | 1,037 `.lean` files, 0 `sorry` in the proof, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), verified by both Lean 4 kernel and `nanoda` ([archived report](minimal-cone/clifford_gaussian_return-lean4.36.0/metadata/REPORT.md)). |

### OpenAI Math Problems (`openai/`)

Eight Lean 4 formal proofs from our `hmzprover/lean-check-24` verified proof collection (all Lean `v4.35.0-rc3`). Each directory name ends in its Lean version:

| Problem | Directory | Lean Files |
|---|---|--:|
| OAI #074 — Kakeya Conjecture in 4 Dimensions | [`openai/oai_074_kakeya_four_dimensions-lean4.35.0-rc3/`](openai/oai_074_kakeya_four_dimensions-lean4.35.0-rc3/README.md) | 10,278 |
| OAI #078 — Bochner–Riesz Conjecture in $\mathbb{R}^3$ | [`openai/oai_078_bochner_riesz_three-lean4.35.0-rc3/`](openai/oai_078_bochner_riesz_three-lean4.35.0-rc3/README.md) | 3,413 |
| OAI #101 — Simplex Isotropic Constant | [`openai/oai_101_simplex_isotropic_constant-lean4.35.0-rc3/`](openai/oai_101_simplex_isotropic_constant-lean4.35.0-rc3/README.md) | 688 |
| OAI #259 — Group Without Fixed Price | [`openai/oai_259_group_without_fixed_price-lean4.35.0-rc3/`](openai/oai_259_group_without_fixed_price-lean4.35.0-rc3/README.md) | 302 |
| OAI #284 — Quartic Randomized vs. Quantum Query Separation | [`openai/oai_284_quartic_randomized_quantum_query-lean4.35.0-rc3/`](openai/oai_284_quartic_randomized_quantum_query-lean4.35.0-rc3/README.md) | 299 |
| OAI #304 — Hilbert–Smith Conjecture (Every Finite Dimension) | [`openai/oai_304_hilbert_smith-lean4.35.0-rc3/`](openai/oai_304_hilbert_smith-lean4.35.0-rc3/README.md) | 3,115 |
| OAI #332 — Metric Markov Cotype $L^1$ | [`openai/oai_332_metric_markov_cotype_l1-lean4.35.0-rc3/`](openai/oai_332_metric_markov_cotype_l1-lean4.35.0-rc3/README.md) | 17 |
| OAI #377 — $\infty$-Harmonic Functions $C^{1,\alpha}$ Regularity | [`openai/oai_377_infinity_harmonic_c1alpha-lean4.35.0-rc3/`](openai/oai_377_infinity_harmonic_c1alpha-lean4.35.0-rc3/README.md) | 259 |

Earlier versions of the same proofs, on Lean `v4.33.0` (the roots before the port to `v4.35.0-rc3`):

- [`openai/oai_101_simplex_isotropic_constant-lean4.33.0/`](openai/oai_101_simplex_isotropic_constant-lean4.33.0/)
- [`openai/oai_259_group_without_fixed_price-lean4.33.0/`](openai/oai_259_group_without_fixed_price-lean4.33.0/)
- [`openai/oai_284_quartic_randomized_quantum_query-lean4.33.0/`](openai/oai_284_quartic_randomized_quantum_query-lean4.33.0/)
- [`openai/oai_332_metric_markov_cotype_l1-lean4.33.0/`](openai/oai_332_metric_markov_cotype_l1-lean4.33.0/)

### Putnam (`putnam/`)

[`putnam/putnambench-lean4.27.0/`](putnam/putnambench-lean4.27.0/): 672 Lean files from the `Putnam-bench-verified/` folder of
[`humanfia-lab/putnam`](https://huggingface.co/datasets/humanfia-lab/putnam/tree/9d1ab43046b7f0671e3590b7451527d374bdf6ef/Putnam-bench-verified),
organized by year (1962–2025), with their original contents preserved.
Uses Lean `v4.27.0` and Mathlib `v4.27.0` (`a3a10db0`).
Two upstream files (`Putnam1974B1.lean` and `Putnam2013A5.lean`) contain `sorry`;
the source folder's name does not imply that every file is a complete proof.
See [the PutnamBench README](putnam/putnambench-lean4.27.0/README.md) for download reproduction,
integrity checks, and commands to check one or all files.

[`putnam/putnambench-lean4.36.0/`](putnam/putnambench-lean4.36.0/): the same proofs ported to Lean `v4.36.0` / Mathlib `v4.36.0` (671 problems; `putnam_2013_a5` is missing). Statements are PutnamBench's, re-spelled only where they no longer elaborate (see its `PROVENANCE.json`).

Putnam 2025, one Lean-Eval-style workspace per problem, statements from PutnamBench unchanged (Lean `v4.33.0`):

- [`putnam/putnam_2025_a1-lean4.33.0/`](putnam/putnam_2025_a1-lean4.33.0/)
- [`putnam/putnam_2025_a2-lean4.33.0/`](putnam/putnam_2025_a2-lean4.33.0/)
- [`putnam/putnam_2025_a3-lean4.33.0/`](putnam/putnam_2025_a3-lean4.33.0/)
- [`putnam/putnam_2025_a4-lean4.33.0/`](putnam/putnam_2025_a4-lean4.33.0/)
- [`putnam/putnam_2025_a5-lean4.33.0/`](putnam/putnam_2025_a5-lean4.33.0/)
- [`putnam/putnam_2025_a6-lean4.33.0/`](putnam/putnam_2025_a6-lean4.33.0/)
- [`putnam/putnam_2025_b1-lean4.33.0/`](putnam/putnam_2025_b1-lean4.33.0/)
- [`putnam/putnam_2025_b2-lean4.33.0/`](putnam/putnam_2025_b2-lean4.33.0/)
- [`putnam/putnam_2025_b3-lean4.33.0/`](putnam/putnam_2025_b3-lean4.33.0/)
- [`putnam/putnam_2025_b4-lean4.33.0/`](putnam/putnam_2025_b4-lean4.33.0/)
- [`putnam/putnam_2025_b5-lean4.33.0/`](putnam/putnam_2025_b5-lean4.33.0/)
- [`putnam/putnam_2025_b6-lean4.33.0/`](putnam/putnam_2025_b6-lean4.33.0/)

### Lean-Eval problems (`lean-eval/`)

Solutions to problems of the [Lean-Eval](https://github.com/leanprover/lean-eval) benchmark, each a complete Lean-Eval workspace (trusted files `Challenge.lean`, `Solution.lean`, `WorkspaceTest.lean` from the benchmark; the proof in `Submission.lean` and `Submission/`). A proof of every problem here is also published in [`humanfia-lab/lean-eval-source`](https://huggingface.co/datasets/humanfia-lab/lean-eval-source); the other directories of the same problem are our ports of it to other Lean versions. A problem with more than one Lean version has one directory per version; every directory is `<problem>-lean<version>`. Build with `lake exe cache get && lake build`.

407 workspaces:

| Directory | Lean |
|---|---|
| [`lean-eval/H1_not_closedComplemented-lean4.32.0-rc1/`](lean-eval/H1_not_closedComplemented-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/H1_not_closedComplemented-lean4.36.0/`](lean-eval/H1_not_closedComplemented-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/abel_ruffini-lean4.32.0-rc1/`](lean-eval/abel_ruffini-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/abel_ruffini-lean4.36.0/`](lean-eval/abel_ruffini-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/adoCharZero-lean4.33.0/`](lean-eval/adoCharZero-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/adoCharZero-lean4.36.0/`](lean-eval/adoCharZero-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/adoIwasawa-lean4.33.0/`](lean-eval/adoIwasawa-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/adoIwasawa-lean4.36.0/`](lean-eval/adoIwasawa-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/alternating_sign_matrix_count-lean4.32.0-rc1/`](lean-eval/alternating_sign_matrix_count-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/alternating_sign_matrix_count-lean4.32.2/`](lean-eval/alternating_sign_matrix_count-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/alternating_sign_matrix_count-lean4.36.0/`](lean-eval/alternating_sign_matrix_count-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/anosov_bowen_shadowing-lean4.32.0-rc1/`](lean-eval/anosov_bowen_shadowing-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/anosov_bowen_shadowing-lean4.36.0/`](lean-eval/anosov_bowen_shadowing-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/baer_suzuki-lean4.32.0-rc1/`](lean-eval/baer_suzuki-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/baer_suzuki-lean4.36.0/`](lean-eval/baer_suzuki-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/balanceable_bounded_partitions-lean4.32.0-rc1/`](lean-eval/balanceable_bounded_partitions-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/balanceable_bounded_partitions-lean4.36.0/`](lean-eval/balanceable_bounded_partitions-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/banach_alaoglu_bourbaki-lean4.32.0-rc1/`](lean-eval/banach_alaoglu_bourbaki-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/banach_alaoglu_bourbaki-lean4.36.0/`](lean-eval/banach_alaoglu_bourbaki-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/bauer_extreme_point_uniqueness-lean4.32.0-rc1/`](lean-eval/bauer_extreme_point_uniqueness-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/bauer_extreme_point_uniqueness-lean4.36.0/`](lean-eval/bauer_extreme_point_uniqueness-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/bezout_projective_multiplicity-lean4.32.0-rc1/`](lean-eval/bezout_projective_multiplicity-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/bezout_projective_multiplicity-lean4.36.0/`](lean-eval/bezout_projective_multiplicity-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/boone_higman_embedding-lean4.32.0-rc1/`](lean-eval/boone_higman_embedding-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/boone_higman_embedding-lean4.36.0/`](lean-eval/boone_higman_embedding-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/boone_higman_simple-lean4.32.0-rc1/`](lean-eval/boone_higman_simple-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/boone_higman_simple-lean4.36.0/`](lean-eval/boone_higman_simple-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brauer_character_in_cyclotomic-lean4.32.0-rc1/`](lean-eval/brauer_character_in_cyclotomic-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brauer_character_in_cyclotomic-lean4.36.0/`](lean-eval/brauer_character_in_cyclotomic-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brauer_fowler-lean4.32.0-rc1/`](lean-eval/brauer_fowler-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brauer_fowler-lean4.36.0/`](lean-eval/brauer_fowler-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brauer_splitting_field-lean4.32.0-rc1/`](lean-eval/brauer_splitting_field-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brauer_splitting_field-lean4.32.2/`](lean-eval/brauer_splitting_field-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/brauer_splitting_field-lean4.36.0/`](lean-eval/brauer_splitting_field-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brauer_suzuki-lean4.32.2/`](lean-eval/brauer_suzuki-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/brauer_suzuki-lean4.36.0/`](lean-eval/brauer_suzuki-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brouwer_fixed_point-lean4.32.0-rc1/`](lean-eval/brouwer_fixed_point-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brouwer_fixed_point-lean4.36.0/`](lean-eval/brouwer_fixed_point-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brun_constant_converges-lean4.32.0-rc1/`](lean-eval/brun_constant_converges-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brun_constant_converges-lean4.36.0/`](lean-eval/brun_constant_converges-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/bvp_comparison-lean4.32.0-rc1/`](lean-eval/bvp_comparison-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/bvp_comparison-lean4.36.0/`](lean-eval/bvp_comparison-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/cauchy_kovalevskaya-lean4.32.0-rc1/`](lean-eval/cauchy_kovalevskaya-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cauchy_kovalevskaya-lean4.36.0/`](lean-eval/cauchy_kovalevskaya-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/chebyshev_sign_change-lean4.32.0-rc1/`](lean-eval/chebyshev_sign_change-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/chebyshev_sign_change-lean4.36.0/`](lean-eval/chebyshev_sign_change-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/chen_theorem-lean4.34.0/`](lean-eval/chen_theorem-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/chen_theorem-lean4.36.0/`](lean-eval/chen_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/choquet_representation_theorem-lean4.32.0-rc1/`](lean-eval/choquet_representation_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/choquet_representation_theorem-lean4.36.0/`](lean-eval/choquet_representation_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/chudnovsky_formula_for_pi_inv-lean4.33.0/`](lean-eval/chudnovsky_formula_for_pi_inv-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/chudnovsky_formula_for_pi_inv-lean4.34.0/`](lean-eval/chudnovsky_formula_for_pi_inv-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/chudnovsky_formula_for_pi_inv-lean4.36.0/`](lean-eval/chudnovsky_formula_for_pi_inv-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/ci_regenerate_main_check-lean4.32.0-rc1/`](lean-eval/ci_regenerate_main_check-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/ci_regenerate_main_check-lean4.36.0/`](lean-eval/ci_regenerate_main_check-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/coherent_cohomology_finite_dimensional-lean4.33.0/`](lean-eval/coherent_cohomology_finite_dimensional-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/coherent_cohomology_finite_dimensional-lean4.36.0/`](lean-eval/coherent_cohomology_finite_dimensional-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/commProb_closed-lean4.32.0-rc1/`](lean-eval/commProb_closed-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/commProb_closed-lean4.36.0/`](lean-eval/commProb_closed-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/compact_group_semisimple-lean4.32.0-rc1/`](lean-eval/compact_group_semisimple-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/compact_group_semisimple-lean4.36.0/`](lean-eval/compact_group_semisimple-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/contractibleSpace_houseWithTwoRooms-lean4.32.0-rc1/`](lean-eval/contractibleSpace_houseWithTwoRooms-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/contractibleSpace_houseWithTwoRooms-lean4.36.0/`](lean-eval/contractibleSpace_houseWithTwoRooms-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/conway_knot_not_smoothly_slice-lean4.36.0/`](lean-eval/conway_knot_not_smoothly_slice-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/conway_schneeberger_fifteen-lean4.33.0/`](lean-eval/conway_schneeberger_fifteen-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/conway_schneeberger_fifteen-lean4.34.0/`](lean-eval/conway_schneeberger_fifteen-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/conway_schneeberger_fifteen-lean4.36.0/`](lean-eval/conway_schneeberger_fifteen-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/cubic_decay_asymptotic-lean4.32.0-rc1/`](lean-eval/cubic_decay_asymptotic-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cubic_decay_asymptotic-lean4.36.0/`](lean-eval/cubic_decay_asymptotic-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.0-rc1/`](lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.2/`](lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.36.0/`](lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/cyclotomic_integer_house_le_two-lean4.32.0-rc1/`](lean-eval/cyclotomic_integer_house_le_two-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cyclotomic_integer_house_le_two-lean4.36.0/`](lean-eval/cyclotomic_integer_house_le_two-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/darboux-lean4.32.0-rc1/`](lean-eval/darboux-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/darboux-lean4.36.0/`](lean-eval/darboux-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/deBranges_theorem-lean4.32.0-rc1/`](lean-eval/deBranges_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/deBranges_theorem-lean4.36.0/`](lean-eval/deBranges_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/def_hole_example-lean4.32.0-rc1/`](lean-eval/def_hole_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/def_hole_example-lean4.36.0/`](lean-eval/def_hole_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/dehn_sommerville-lean4.32.0-rc1/`](lean-eval/dehn_sommerville-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/dehn_sommerville-lean4.36.0/`](lean-eval/dehn_sommerville-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/derived_solidification_free_CW_homology-lean4.36.0/`](lean-eval/derived_solidification_free_CW_homology-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/dirichlet_eigenvalues_eq_nat_sq-lean4.32.0-rc1/`](lean-eval/dirichlet_eigenvalues_eq_nat_sq-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/dirichlet_eigenvalues_eq_nat_sq-lean4.36.0/`](lean-eval/dirichlet_eigenvalues_eq_nat_sq-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/duffin_schaeffer-lean4.33.0/`](lean-eval/duffin_schaeffer-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/duffin_schaeffer-lean4.36.0/`](lean-eval/duffin_schaeffer-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/dvd_card_connectedComponent_markoffGraph-lean4.32.0-rc1/`](lean-eval/dvd_card_connectedComponent_markoffGraph-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/dvd_card_connectedComponent_markoffGraph-lean4.36.0/`](lean-eval/dvd_card_connectedComponent_markoffGraph-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/e8_irrep_tensor_square_decomp-lean4.32.0-rc1/`](lean-eval/e8_irrep_tensor_square_decomp-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/entropy_dimension_lyapunov-lean4.32.0-rc1/`](lean-eval/entropy_dimension_lyapunov-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/entropy_dimension_lyapunov-lean4.36.0/`](lean-eval/entropy_dimension_lyapunov-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/equichordal_point_unique-lean4.33.0/`](lean-eval/equichordal_point_unique-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/equichordal_point_unique-lean4.34.0/`](lean-eval/equichordal_point_unique-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/equichordal_point_unique-lean4.36.0/`](lean-eval/equichordal_point_unique-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/erdos_unit_distance_conjecture_false-lean4.33.0/`](lean-eval/erdos_unit_distance_conjecture_false-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/erdos_unit_distance_conjecture_false-lean4.34.0/`](lean-eval/erdos_unit_distance_conjecture_false-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/erdos_unit_distance_conjecture_false-lean4.36.0/`](lean-eval/erdos_unit_distance_conjecture_false-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/euler_lagrange_equation-lean4.32.0-rc1/`](lean-eval/euler_lagrange_equation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/euler_lagrange_equation-lean4.36.0/`](lean-eval/euler_lagrange_equation-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/exists_chiral_knot-lean4.32.0-rc1/`](lean-eval/exists_chiral_knot-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_chiral_knot-lean4.36.0/`](lean-eval/exists_chiral_knot-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/exists_complementary_polynomial_on_unit_circle-lean4.32.0-rc1/`](lean-eval/exists_complementary_polynomial_on_unit_circle-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_complementary_polynomial_on_unit_circle-lean4.36.0/`](lean-eval/exists_complementary_polynomial_on_unit_circle-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/exists_nonisotopic_knots-lean4.32.0-rc1/`](lean-eval/exists_nonisotopic_knots-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_nonisotopic_knots-lean4.33.0/`](lean-eval/exists_nonisotopic_knots-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/exists_nonisotopic_knots-lean4.36.0/`](lean-eval/exists_nonisotopic_knots-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/exists_nonisotopic_link-lean4.32.0-rc1/`](lean-eval/exists_nonisotopic_link-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_nonisotopic_link-lean4.36.0/`](lean-eval/exists_nonisotopic_link-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/families_of_maps_b01-lean4.32.0-rc1/`](lean-eval/families_of_maps_b01-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/families_of_maps_b01-lean4.36.0/`](lean-eval/families_of_maps_b01-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fang_xia_tiling_partition_transitive-lean4.32.0-rc1/`](lean-eval/fang_xia_tiling_partition_transitive-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fang_xia_tiling_partition_transitive-lean4.36.0/`](lean-eval/fang_xia_tiling_partition_transitive-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fary_milnor-lean4.32.0-rc1/`](lean-eval/fary_milnor-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fary_milnor-lean4.36.0/`](lean-eval/fary_milnor-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fatou_julia_dichotomy-lean4.32.0-rc1/`](lean-eval/fatou_julia_dichotomy-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fatou_julia_dichotomy-lean4.36.0/`](lean-eval/fatou_julia_dichotomy-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/finite_graph_ramsey_theorem-lean4.32.0-rc1/`](lean-eval/finite_graph_ramsey_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/finite_graph_ramsey_theorem-lean4.36.0/`](lean-eval/finite_graph_ramsey_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow-lean4.32.0-rc1/`](lean-eval/finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow-lean4.36.0/`](lean-eval/finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fourier_dirichlet_fejer-lean4.32.0-rc1/`](lean-eval/fourier_dirichlet_fejer-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fourier_dirichlet_fejer-lean4.36.0/`](lean-eval/fourier_dirichlet_fejer-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fraser_kakeya_fourier_decay-lean4.32.0-rc1/`](lean-eval/fraser_kakeya_fourier_decay-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fraser_kakeya_fourier_decay-lean4.36.0/`](lean-eval/fraser_kakeya_fourier_decay-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/frobenius_group_determinant-lean4.32.0-rc1/`](lean-eval/frobenius_group_determinant-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/frobenius_group_determinant-lean4.36.0/`](lean-eval/frobenius_group_determinant-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/frobenius_kernel_isNormal-lean4.32.0-rc1/`](lean-eval/frobenius_kernel_isNormal-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/frobenius_kernel_isNormal-lean4.36.0/`](lean-eval/frobenius_kernel_isNormal-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fundamental_topos_theory-lean4.32.0-rc1/`](lean-eval/fundamental_topos_theory-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fundamental_topos_theory-lean4.36.0/`](lean-eval/fundamental_topos_theory-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/furstenberg_measure-lean4.33.0/`](lean-eval/furstenberg_measure-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/furstenberg_measure-lean4.36.0/`](lean-eval/furstenberg_measure-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/furstenberg_topological-lean4.32.0-rc1/`](lean-eval/furstenberg_topological-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/furstenberg_topological-lean4.36.0/`](lean-eval/furstenberg_topological-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/g2_irrep_tensor_square_decomp-lean4.34.0/`](lean-eval/g2_irrep_tensor_square_decomp-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/g2_irrep_tensor_square_decomp-lean4.36.0/`](lean-eval/g2_irrep_tensor_square_decomp-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/gauss_wantzel_constructible_polygon-lean4.32.0-rc1/`](lean-eval/gauss_wantzel_constructible_polygon-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/gauss_wantzel_constructible_polygon-lean4.36.0/`](lean-eval/gauss_wantzel_constructible_polygon-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/glAction_range_eq_centralizer_symAction-lean4.32.0-rc1/`](lean-eval/glAction_range_eq_centralizer_symAction-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/glAction_range_eq_centralizer_symAction-lean4.36.0/`](lean-eval/glAction_range_eq_centralizer_symAction-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/glauberman_zStar-lean4.33.0/`](lean-eval/glauberman_zStar-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/glauberman_zStar-lean4.36.0/`](lean-eval/glauberman_zStar-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/gleason_theorem_finite-lean4.32.0-rc1/`](lean-eval/gleason_theorem_finite-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/gleason_theorem_finite-lean4.36.0/`](lean-eval/gleason_theorem_finite-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/gleason_theorem_separable-lean4.32.2/`](lean-eval/gleason_theorem_separable-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/gleason_theorem_separable-lean4.36.0/`](lean-eval/gleason_theorem_separable-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/golod_shafarevich_inequality-lean4.32.0-rc1/`](lean-eval/golod_shafarevich_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/golod_shafarevich_inequality-lean4.36.0/`](lean-eval/golod_shafarevich_inequality-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/gorenstein_walter-lean4.35.0/`](lean-eval/gorenstein_walter-lean4.35.0/) | `v4.35.0` |
| [`lean-eval/gorenstein_walter-lean4.36.0/`](lean-eval/gorenstein_walter-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/green_tao-lean4.33.0/`](lean-eval/green_tao-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/green_tao-lean4.36.0/`](lean-eval/green_tao-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hadwiger-lean4.33.0/`](lean-eval/hadwiger-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/hadwiger-lean4.36.0/`](lean-eval/hadwiger-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/halmos_generic_weak_mixing-lean4.32.0-rc1/`](lean-eval/halmos_generic_weak_mixing-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/halmos_generic_weak_mixing-lean4.36.0/`](lean-eval/halmos_generic_weak_mixing-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hausdorff_absolute_continuity-lean4.32.0-rc1/`](lean-eval/hausdorff_absolute_continuity-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hausdorff_absolute_continuity-lean4.36.0/`](lean-eval/hausdorff_absolute_continuity-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hausdorff_hildebrandt_schoenberg-lean4.32.0-rc1/`](lean-eval/hausdorff_hildebrandt_schoenberg-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hausdorff_hildebrandt_schoenberg-lean4.36.0/`](lean-eval/hausdorff_hildebrandt_schoenberg-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hausdorff_positivity_criterion-lean4.32.0-rc1/`](lean-eval/hausdorff_positivity_criterion-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hausdorff_positivity_criterion-lean4.36.0/`](lean-eval/hausdorff_positivity_criterion-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/heat_kernel_solves_heat_equation-lean4.32.0-rc1/`](lean-eval/heat_kernel_solves_heat_equation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/heat_kernel_solves_heat_equation-lean4.36.0/`](lean-eval/heat_kernel_solves_heat_equation-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/higman_infinite_simple-lean4.32.0-rc1/`](lean-eval/higman_infinite_simple-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/higman_infinite_simple-lean4.36.0/`](lean-eval/higman_infinite_simple-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hippocrates_lunes-lean4.32.0-rc1/`](lean-eval/hippocrates_lunes-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hippocrates_lunes-lean4.36.0/`](lean-eval/hippocrates_lunes-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/honeycomb_connective_constant-lean4.33.0/`](lean-eval/honeycomb_connective_constant-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/honeycomb_connective_constant-lean4.36.0/`](lean-eval/honeycomb_connective_constant-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hopf_rinow-lean4.33.0/`](lean-eval/hopf_rinow-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/hopf_rinow-lean4.36.0/`](lean-eval/hopf_rinow-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hopf_umlaufsatz-lean4.32.0-rc1/`](lean-eval/hopf_umlaufsatz-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hopf_umlaufsatz-lean4.36.0/`](lean-eval/hopf_umlaufsatz-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hurewicz_h1_abelianization-lean4.32.0-rc1/`](lean-eval/hurewicz_h1_abelianization-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hurewicz_h1_abelianization-lean4.36.0/`](lean-eval/hurewicz_h1_abelianization-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/instance_hole_example-lean4.32.0-rc1/`](lean-eval/instance_hole_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/instance_hole_example-lean4.36.0/`](lean-eval/instance_hole_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/irreducible_nonnegative_matrix_has_positive_eigenvector_at_spectralRadius-lean4.32.0-rc1/`](lean-eval/irreducible_nonnegative_matrix_has_positive_eigenvector_at_spectralRadius-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/irreducible_nonnegative_matrix_has_positive_eigenvector_at_spectralRadius-lean4.36.0/`](lean-eval/irreducible_nonnegative_matrix_has_positive_eigenvector_at_spectralRadius-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/ising_2d_phase_transition-lean4.32.2/`](lean-eval/ising_2d_phase_transition-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/ising_2d_phase_transition-lean4.36.0/`](lean-eval/ising_2d_phase_transition-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/isoperimetric_inequality-lean4.32.0-rc1/`](lean-eval/isoperimetric_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/isoperimetric_inequality-lean4.36.0/`](lean-eval/isoperimetric_inequality-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/jordan_brouwer-lean4.32.0-rc1/`](lean-eval/jordan_brouwer-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/jordan_brouwer-lean4.36.0/`](lean-eval/jordan_brouwer-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/jordan_curve-lean4.32.0-rc1/`](lean-eval/jordan_curve-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/jordan_curve-lean4.36.0/`](lean-eval/jordan_curve-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/jordan_normal_form-lean4.32.0-rc1/`](lean-eval/jordan_normal_form-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/jordan_normal_form-lean4.36.0/`](lean-eval/jordan_normal_form-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/kakutani_fixed_point-lean4.32.0-rc1/`](lean-eval/kakutani_fixed_point-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/kakutani_fixed_point-lean4.36.0/`](lean-eval/kakutani_fixed_point-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/kam_invariant_curve-lean4.32.0-rc1/`](lean-eval/kam_invariant_curve-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/kam_invariant_curve-lean4.36.0/`](lean-eval/kam_invariant_curve-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/kirk_normal_structure-lean4.32.0-rc1/`](lean-eval/kirk_normal_structure-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/kirk_normal_structure-lean4.36.0/`](lean-eval/kirk_normal_structure-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/kolmogorov_arnold_superposition-lean4.32.0-rc1/`](lean-eval/kolmogorov_arnold_superposition-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/kolmogorov_arnold_superposition-lean4.36.0/`](lean-eval/kolmogorov_arnold_superposition-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/koszul_formula-lean4.32.0-rc1/`](lean-eval/koszul_formula-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/koszul_formula-lean4.36.0/`](lean-eval/koszul_formula-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/landsberg_schaar-lean4.32.0-rc1/`](lean-eval/landsberg_schaar-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/landsberg_schaar-lean4.36.0/`](lean-eval/landsberg_schaar-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lax_approximation-lean4.32.0-rc1/`](lean-eval/lax_approximation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lax_approximation-lean4.36.0/`](lean-eval/lax_approximation-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/levi_civita_exists_unique-lean4.32.0-rc1/`](lean-eval/levi_civita_exists_unique-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/levi_civita_exists_unique-lean4.36.0/`](lean-eval/levi_civita_exists_unique-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lidskii_inequality-lean4.32.0-rc1/`](lean-eval/lidskii_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lidskii_inequality-lean4.36.0/`](lean-eval/lidskii_inequality-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lidskii_last-lean4.32.0-rc1/`](lean-eval/lidskii_last-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lidskii_last-lean4.36.0/`](lean-eval/lidskii_last-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lindemann-lean4.32.0-rc1/`](lean-eval/lindemann-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lindemann-lean4.36.0/`](lean-eval/lindemann-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lindemann_weierstrass-lean4.32.0-rc1/`](lean-eval/lindemann_weierstrass-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lindemann_weierstrass-lean4.36.0/`](lean-eval/lindemann_weierstrass-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/linear_ode_asymptotic_stability-lean4.32.0-rc1/`](lean-eval/linear_ode_asymptotic_stability-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/linear_ode_asymptotic_stability-lean4.36.0/`](lean-eval/linear_ode_asymptotic_stability-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/liouville_arnold-lean4.32.0-rc1/`](lean-eval/liouville_arnold-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/liouville_arnold-lean4.36.0/`](lean-eval/liouville_arnold-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/list_append_singleton_length-lean4.32.0-rc1/`](lean-eval/list_append_singleton_length-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/list_append_singleton_length-lean4.36.0/`](lean-eval/list_append_singleton_length-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lp_maximum_principle-lean4.32.0-rc1/`](lean-eval/lp_maximum_principle-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lp_maximum_principle-lean4.36.0/`](lean-eval/lp_maximum_principle-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/m23_irrep_tensor_square_decomp-lean4.32.2/`](lean-eval/m23_irrep_tensor_square_decomp-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/m23_irrep_tensor_square_decomp-lean4.36.0/`](lean-eval/m23_irrep_tensor_square_decomp-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mandelbar_not_path_connected-lean4.35.0-rc3/`](lean-eval/mandelbar_not_path_connected-lean4.35.0-rc3/) | `v4.35.0-rc3` |
| [`lean-eval/mandelbar_not_path_connected-lean4.36.0/`](lean-eval/mandelbar_not_path_connected-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mandelbrot_connected-lean4.32.0-rc1/`](lean-eval/mandelbrot_connected-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mandelbrot_connected-lean4.32.2/`](lean-eval/mandelbrot_connected-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/mandelbrot_connected-lean4.36.0/`](lean-eval/mandelbrot_connected-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/margulis_ruelle-lean4.32.0-rc1/`](lean-eval/margulis_ruelle-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/margulis_ruelle-lean4.36.0/`](lean-eval/margulis_ruelle-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/martinet_totally_real_towers-lean4.34.0/`](lean-eval/martinet_totally_real_towers-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/martinet_totally_real_towers-lean4.36.0/`](lean-eval/martinet_totally_real_towers-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mazur_torsion-lean4.36.0/`](lean-eval/mazur_torsion-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mem_convexHull_finset_extremePoints_of_mem_compact_convex-lean4.32.0-rc1/`](lean-eval/mem_convexHull_finset_extremePoints_of_mem_compact_convex-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mem_convexHull_finset_extremePoints_of_mem_compact_convex-lean4.36.0/`](lean-eval/mem_convexHull_finset_extremePoints_of_mem_compact_convex-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mergelyan_theorem-lean4.32.0-rc1/`](lean-eval/mergelyan_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mergelyan_theorem-lean4.36.0/`](lean-eval/mergelyan_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/monge_kantorovich-lean4.32.0-rc1/`](lean-eval/monge_kantorovich-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/monge_kantorovich-lean4.36.0/`](lean-eval/monge_kantorovich-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/moran_equality_affine-lean4.32.0-rc1/`](lean-eval/moran_equality_affine-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/moran_equality_affine-lean4.36.0/`](lean-eval/moran_equality_affine-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/morley_categoricity_theorem-lean4.33.0/`](lean-eval/morley_categoricity_theorem-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/morley_categoricity_theorem-lean4.36.0/`](lean-eval/morley_categoricity_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/morley_theorem-lean4.32.0-rc1/`](lean-eval/morley_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/morley_theorem-lean4.36.0/`](lean-eval/morley_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/morse_inequality-lean4.33.0/`](lean-eval/morse_inequality-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/morse_inequality-lean4.36.0/`](lean-eval/morse_inequality-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mountain_pass-lean4.32.0-rc1/`](lean-eval/mountain_pass-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mountain_pass-lean4.36.0/`](lean-eval/mountain_pass-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.32.0-rc1/`](lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.36.0/`](lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/multi_hole_helpers_example-lean4.32.0-rc1/`](lean-eval/multi_hole_helpers_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/multi_hole_helpers_example-lean4.36.0/`](lean-eval/multi_hole_helpers_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/nash_equilibrium_exists-lean4.32.0-rc1/`](lean-eval/nash_equilibrium_exists-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/nash_equilibrium_exists-lean4.36.0/`](lean-eval/nash_equilibrium_exists-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/noncomputable_hole_example-lean4.32.0-rc1/`](lean-eval/noncomputable_hole_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/noncomputable_hole_example-lean4.36.0/`](lean-eval/noncomputable_hole_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/nonlinear_three_manifold_group-lean4.32.0-rc1/`](lean-eval/nonlinear_three_manifold_group-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/nonlinear_three_manifold_group-lean4.36.0/`](lean-eval/nonlinear_three_manifold_group-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/normal_spectral_theorem-lean4.32.0-rc1/`](lean-eval/normal_spectral_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/normal_spectral_theorem-lean4.36.0/`](lean-eval/normal_spectral_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/novikov_unsolvable-lean4.32.0-rc1/`](lean-eval/novikov_unsolvable-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/novikov_unsolvable-lean4.36.0/`](lean-eval/novikov_unsolvable-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/nyquist_shannon_sampling-lean4.32.0-rc1/`](lean-eval/nyquist_shannon_sampling-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/nyquist_shannon_sampling-lean4.36.0/`](lean-eval/nyquist_shannon_sampling-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/oppenheim_inequality-lean4.32.0-rc1/`](lean-eval/oppenheim_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/oppenheim_inequality-lean4.36.0/`](lean-eval/oppenheim_inequality-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/ornstein_weiss_rokhlin-lean4.32.0-rc1/`](lean-eval/ornstein_weiss_rokhlin-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/ornstein_weiss_rokhlin-lean4.36.0/`](lean-eval/ornstein_weiss_rokhlin-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/parallel_postulate_independent-lean4.32.0-rc1/`](lean-eval/parallel_postulate_independent-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/parallel_postulate_independent-lean4.36.0/`](lean-eval/parallel_postulate_independent-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pascal-lean4.32.0-rc1/`](lean-eval/pascal-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pascal-lean4.36.0/`](lean-eval/pascal-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/peano_existence-lean4.32.0-rc1/`](lean-eval/peano_existence-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/peano_existence-lean4.36.0/`](lean-eval/peano_existence-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pell_solution_convergent-lean4.32.0-rc1/`](lean-eval/pell_solution_convergent-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pell_solution_convergent-lean4.36.0/`](lean-eval/pell_solution_convergent-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/permute_to_unimodal-lean4.32.0-rc1/`](lean-eval/permute_to_unimodal-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/permute_to_unimodal-lean4.36.0/`](lean-eval/permute_to_unimodal-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pesin_formula-lean4.32.0-rc1/`](lean-eval/pesin_formula-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pesin_formula-lean4.36.0/`](lean-eval/pesin_formula-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pi1_circle_mulEquiv_int-lean4.32.0-rc1/`](lean-eval/pi1_circle_mulEquiv_int-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pi1_circle_mulEquiv_int-lean4.36.0/`](lean-eval/pi1_circle_mulEquiv_int-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pi3_sphere_two_mulEquiv_int-lean4.32.0-rc1/`](lean-eval/pi3_sphere_two_mulEquiv_int-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pi3_sphere_two_mulEquiv_int-lean4.36.0/`](lean-eval/pi3_sphere_two_mulEquiv_int-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pi_succ_sphere_n_mulEquiv_zmod_two-lean4.33.0/`](lean-eval/pi_succ_sphere_n_mulEquiv_zmod_two-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/pi_succ_sphere_n_mulEquiv_zmod_two-lean4.34.0/`](lean-eval/pi_succ_sphere_n_mulEquiv_zmod_two-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/pi_succ_sphere_n_mulEquiv_zmod_two-lean4.36.0/`](lean-eval/pi_succ_sphere_n_mulEquiv_zmod_two-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pick-lean4.32.0-rc1/`](lean-eval/pick-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pick-lean4.36.0/`](lean-eval/pick-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.0-rc1/`](lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.2/`](lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/pin_sphere_n_mulEquiv_int-lean4.36.0/`](lean-eval/pin_sphere_n_mulEquiv_int-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/platonic_classification-lean4.32.0-rc1/`](lean-eval/platonic_classification-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/platonic_classification-lean4.32.2/`](lean-eval/platonic_classification-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/platonic_classification-lean4.36.0/`](lean-eval/platonic_classification-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/poincare_3d_smooth-lean4.35.0-rc3/`](lean-eval/poincare_3d_smooth-lean4.35.0-rc3/) | `v4.35.0-rc3` |
| [`lean-eval/poincare_3d_smooth-lean4.36.0/`](lean-eval/poincare_3d_smooth-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/poincare_3d_topological-lean4.35.0-rc3/`](lean-eval/poincare_3d_topological-lean4.35.0-rc3/) | `v4.35.0-rc3` |
| [`lean-eval/poincare_3d_topological-lean4.36.0/`](lean-eval/poincare_3d_topological-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/poincare_bendixson-lean4.32.0-rc1/`](lean-eval/poincare_bendixson-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/poincare_bendixson-lean4.36.0/`](lean-eval/poincare_bendixson-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/poincare_siegel_linearisation-lean4.32.0-rc1/`](lean-eval/poincare_siegel_linearisation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/poincare_siegel_linearisation-lean4.36.0/`](lean-eval/poincare_siegel_linearisation-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/posSemidef_map_exp-lean4.32.0-rc1/`](lean-eval/posSemidef_map_exp-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/posSemidef_map_exp-lean4.36.0/`](lean-eval/posSemidef_map_exp-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/rado_riemannSurface-lean4.33.0/`](lean-eval/rado_riemannSurface-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/rado_riemannSurface-lean4.36.0/`](lean-eval/rado_riemannSurface-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/radon_transform_inversion-lean4.32.0-rc1/`](lean-eval/radon_transform_inversion-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/radon_transform_inversion-lean4.36.0/`](lean-eval/radon_transform_inversion-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/regular_value_ae-lean4.32.0-rc1/`](lean-eval/regular_value_ae-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/regular_value_ae-lean4.36.0/`](lean-eval/regular_value_ae-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/riesz_brothers_theorem-lean4.32.0-rc1/`](lean-eval/riesz_brothers_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/riesz_brothers_theorem-lean4.36.0/`](lean-eval/riesz_brothers_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/rising_sun_lemma-lean4.32.0-rc1/`](lean-eval/rising_sun_lemma-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/rising_sun_lemma-lean4.36.0/`](lean-eval/rising_sun_lemma-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/rokhlin_lemma-lean4.32.0-rc1/`](lean-eval/rokhlin_lemma-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/rokhlin_lemma-lean4.36.0/`](lean-eval/rokhlin_lemma-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/rouche_zero_count_eq-lean4.32.0-rc1/`](lean-eval/rouche_zero_count_eq-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/rouche_zero_count_eq-lean4.36.0/`](lean-eval/rouche_zero_count_eq-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/runge_theorem-lean4.32.0-rc1/`](lean-eval/runge_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/runge_theorem-lean4.36.0/`](lean-eval/runge_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sard_theorem-lean4.32.0-rc1/`](lean-eval/sard_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sard_theorem-lean4.36.0/`](lean-eval/sard_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/schauder_fixed_point-lean4.32.0-rc1/`](lean-eval/schauder_fixed_point-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/schauder_fixed_point-lean4.36.0/`](lean-eval/schauder_fixed_point-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/schlafli_classification-lean4.32.0-rc1/`](lean-eval/schlafli_classification-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/schlafli_classification-lean4.32.2/`](lean-eval/schlafli_classification-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/schlafli_classification-lean4.36.0/`](lean-eval/schlafli_classification-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/schoenflies-lean4.33.0/`](lean-eval/schoenflies-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/schoenflies-lean4.36.0/`](lean-eval/schoenflies-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/semilinear_poisson_radial_symmetry-lean4.32.0-rc1/`](lean-eval/semilinear_poisson_radial_symmetry-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/semilinear_poisson_radial_symmetry-lean4.36.0/`](lean-eval/semilinear_poisson_radial_symmetry-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/shannon_capacity_pentagon-lean4.32.0-rc1/`](lean-eval/shannon_capacity_pentagon-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/shannon_capacity_pentagon-lean4.36.0/`](lean-eval/shannon_capacity_pentagon-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/smooth_knot_has_quadrisecant-lean4.35.0-rc3/`](lean-eval/smooth_knot_has_quadrisecant-lean4.35.0-rc3/) | `v4.35.0-rc3` |
| [`lean-eval/smooth_knot_has_quadrisecant-lean4.36.0/`](lean-eval/smooth_knot_has_quadrisecant-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sobolev_embedding_morrey-lean4.32.0-rc1/`](lean-eval/sobolev_embedding_morrey-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sobolev_embedding_morrey-lean4.36.0/`](lean-eval/sobolev_embedding_morrey-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/solvable_by_radicals_converse-lean4.32.0-rc1/`](lean-eval/solvable_by_radicals_converse-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/solvable_by_radicals_converse-lean4.36.0/`](lean-eval/solvable_by_radicals_converse-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sphere_theorem_differentiable-lean4.35.0-rc3/`](lean-eval/sphere_theorem_differentiable-lean4.35.0-rc3/) | `v4.35.0-rc3` |
| [`lean-eval/sphere_theorem_differentiable-lean4.36.0/`](lean-eval/sphere_theorem_differentiable-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sphere_theorem_topological-lean4.33.0/`](lean-eval/sphere_theorem_topological-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/sphere_theorem_topological-lean4.36.0/`](lean-eval/sphere_theorem_topological-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/stable_unstable_manifolds-lean4.32.0-rc1/`](lean-eval/stable_unstable_manifolds-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/stable_unstable_manifolds-lean4.36.0/`](lean-eval/stable_unstable_manifolds-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/strong_mason_conjecture-lean4.32.2/`](lean-eval/strong_mason_conjecture-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/strong_mason_conjecture-lean4.36.0/`](lean-eval/strong_mason_conjecture-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/strong_subadditivity-lean4.32.0-rc1/`](lean-eval/strong_subadditivity-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/strong_subadditivity-lean4.36.0/`](lean-eval/strong_subadditivity-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sturm-lean4.32.0-rc1/`](lean-eval/sturm-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sturm-lean4.36.0/`](lean-eval/sturm-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sturm_separation-lean4.32.0-rc1/`](lean-eval/sturm_separation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sturm_separation-lean4.36.0/`](lean-eval/sturm_separation-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.32.0-rc1/`](lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.36.0/`](lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/symAction_range_eq_centralizer_glAction-lean4.32.0-rc1/`](lean-eval/symAction_range_eq_centralizer_glAction-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/symAction_range_eq_centralizer_glAction-lean4.36.0/`](lean-eval/symAction_range_eq_centralizer_glAction-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/symplectic_matrix_det-lean4.32.0-rc1/`](lean-eval/symplectic_matrix_det-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/symplectic_matrix_det-lean4.36.0/`](lean-eval/symplectic_matrix_det-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/szemeredi-lean4.33.0/`](lean-eval/szemeredi-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/szemeredi-lean4.36.0/`](lean-eval/szemeredi-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/thue_siegel_roth-lean4.33.0/`](lean-eval/thue_siegel_roth-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/thue_siegel_roth-lean4.36.0/`](lean-eval/thue_siegel_roth-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/trace_cayley_hamilton_newton-lean4.32.0-rc1/`](lean-eval/trace_cayley_hamilton_newton-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/trace_cayley_hamilton_newton-lean4.36.0/`](lean-eval/trace_cayley_hamilton_newton-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/turing_recursive_equiv-lean4.32.0-rc1/`](lean-eval/turing_recursive_equiv-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/turing_recursive_equiv-lean4.36.0/`](lean-eval/turing_recursive_equiv-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/tverberg_theorem-lean4.32.0-rc1/`](lean-eval/tverberg_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/tverberg_theorem-lean4.36.0/`](lean-eval/tverberg_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/two_plus_two-lean4.32.0-rc1/`](lean-eval/two_plus_two-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/two_plus_two-lean4.36.0/`](lean-eval/two_plus_two-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/uniformization-lean4.34.0/`](lean-eval/uniformization-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/uniformization-lean4.36.0/`](lean-eval/uniformization-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/unit_distance_upper_bound-lean4.32.0-rc1/`](lean-eval/unit_distance_upper_bound-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/unit_distance_upper_bound-lean4.32.2/`](lean-eval/unit_distance_upper_bound-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/unit_distance_upper_bound-lean4.36.0/`](lean-eval/unit_distance_upper_bound-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/upper_bound_simplicial_spheres-lean4.32.2/`](lean-eval/upper_bound_simplicial_spheres-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/upper_bound_simplicial_spheres-lean4.36.0/`](lean-eval/upper_bound_simplicial_spheres-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/variable_binder_example-lean4.32.0-rc1/`](lean-eval/variable_binder_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/variable_binder_example-lean4.36.0/`](lean-eval/variable_binder_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/vinogradov_mean_value-lean4.33.0/`](lean-eval/vinogradov_mean_value-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/vinogradov_mean_value-lean4.36.0/`](lean-eval/vinogradov_mean_value-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/vonNeumann_doubleCommutant_tfae-lean4.32.0-rc1/`](lean-eval/vonNeumann_doubleCommutant_tfae-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/vonNeumann_doubleCommutant_tfae-lean4.36.0/`](lean-eval/vonNeumann_doubleCommutant_tfae-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/wallpaper_groups_17-lean4.32.0-rc1/`](lean-eval/wallpaper_groups_17-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/wallpaper_groups_17-lean4.32.2/`](lean-eval/wallpaper_groups_17-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wallpaper_groups_17-lean4.36.0/`](lean-eval/wallpaper_groups_17-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/watanabe_four_dim_smale_disproof-lean4.36.0/`](lean-eval/watanabe_four_dim_smale_disproof-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/weak_morse_inequality-lean4.33.0/`](lean-eval/weak_morse_inequality-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/weak_morse_inequality-lean4.36.0/`](lean-eval/weak_morse_inequality-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/weinstein_conjecture_dim3-lean4.36.0/`](lean-eval/weinstein_conjecture_dim3-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/wieferich_g_three-lean4.32.2/`](lean-eval/wieferich_g_three-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wieferich_g_three-lean4.36.0/`](lean-eval/wieferich_g_three-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/wiener_atom_detection-lean4.32.2/`](lean-eval/wiener_atom_detection-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wiener_atom_detection-lean4.36.0/`](lean-eval/wiener_atom_detection-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/wiener_inverse_closed-lean4.32.2/`](lean-eval/wiener_inverse_closed-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wiener_inverse_closed-lean4.36.0/`](lean-eval/wiener_inverse_closed-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/wiener_levy_analytic_calculus-lean4.32.2/`](lean-eval/wiener_levy_analytic_calculus-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wiener_levy_analytic_calculus-lean4.36.0/`](lean-eval/wiener_levy_analytic_calculus-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/wigner_semicircle-lean4.33.0/`](lean-eval/wigner_semicircle-lean4.33.0/) | `v4.33.0` |
| [`lean-eval/wigner_semicircle-lean4.36.0/`](lean-eval/wigner_semicircle-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/zhang_bounded_prime_gaps-lean4.34.0/`](lean-eval/zhang_bounded_prime_gaps-lean4.34.0/) | `v4.34.0` |
| [`lean-eval/zhang_bounded_prime_gaps-lean4.36.0/`](lean-eval/zhang_bounded_prime_gaps-lean4.36.0/) | `v4.36.0` |

### Differential geometry library (`geometrization/`)

The `DifferentialGeometry` library (also at [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry)), used by the Poincaré-conjecture proofs.

- [`geometrization/differential-geometry-lean4.35.0-rc3/`](geometrization/differential-geometry-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)

### Simon's Geometric Measure Theory (`simon-gmt/`)

Chapters of L. Simon, *Introduction to Geometric Measure Theory*, one workspace per chapter (also at [ZhengyangZhang06/gmt-formalize](https://github.com/ZhengyangZhang06/gmt-formalize)).

- [`simon-gmt/ch01-lean4.35.0-rc3/`](simon-gmt/ch01-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch02-lean4.35.0-rc3/`](simon-gmt/ch02-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch03-lean4.35.0-rc3/`](simon-gmt/ch03-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch04-lean4.35.0-rc3/`](simon-gmt/ch04-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch05-lean4.35.0-rc3/`](simon-gmt/ch05-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch08-lean4.35.0-rc3/`](simon-gmt/ch08-lean4.35.0-rc3/) (Lean `v4.35.0-rc3`)

### Quantum information and quantum algorithms (`quantum/`)

The QIT and QAlg benchmarks with their proofs (also at [humanfia/lean-qit-qlg](https://github.com/humanfia/lean-qit-qlg) and the Hugging Face datasets `humanfia-lab/QIT`, `humanfia-lab/QAlg`).

- [`quantum/qalg-lean4.31.0/`](quantum/qalg-lean4.31.0/) (Lean `v4.31.0`)
- [`quantum/qit-lean4.30.0/`](quantum/qit-lean4.30.0/) (Lean `v4.30.0`)

### IMO (`imo/`)

IMO 2026 statements and proofs (also at [humanfia/imo2026](https://github.com/humanfia/imo2026) and `humanfia-lab/IMO2026`):

- [`imo/imo2026-lean4.31.0/`](imo/imo2026-lean4.31.0/) (Lean `v4.31.0`)

IMO 2021–2026 proofs found by our LOT prover, one Lean-Eval-style workspace per problem (`lot-imo<year>_p<n>-lean<version>`). Statements of 2021–2025 are from [dwrensha/compfiles](https://github.com/dwrensha/compfiles) (Apache-2.0; proofs stripped, the answer of a determine problem written into the statement), those of 2026 from [AxiomMath/IMO2026](https://github.com/AxiomMath/IMO2026) (MIT, Copyright (c) 2026 Axiom Math); each workspace carries that license as `STATEMENT_LICENSE`, which covers the statement only. `PROVENANCE.json` names the model and prover run.

| Directory | Lean |
|---|---|
| [`imo/lot-imo2021_p1-lean4.35.0/`](imo/lot-imo2021_p1-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2021_p2-lean4.35.0/`](imo/lot-imo2021_p2-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2021_p3-lean4.35.0/`](imo/lot-imo2021_p3-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2021_p4-lean4.35.0/`](imo/lot-imo2021_p4-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2021_p5-lean4.35.0/`](imo/lot-imo2021_p5-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2021_p6-lean4.35.0/`](imo/lot-imo2021_p6-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2022_p1-lean4.35.0/`](imo/lot-imo2022_p1-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2022_p2-lean4.35.0/`](imo/lot-imo2022_p2-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2022_p3-lean4.35.0/`](imo/lot-imo2022_p3-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2022_p4-lean4.35.0/`](imo/lot-imo2022_p4-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2022_p5-lean4.35.0/`](imo/lot-imo2022_p5-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2022_p6-lean4.35.0/`](imo/lot-imo2022_p6-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2023_p1-lean4.35.0/`](imo/lot-imo2023_p1-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2023_p2-lean4.35.0/`](imo/lot-imo2023_p2-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2023_p3-lean4.35.0/`](imo/lot-imo2023_p3-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2023_p4-lean4.35.0/`](imo/lot-imo2023_p4-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2023_p5-lean4.35.0/`](imo/lot-imo2023_p5-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2023_p6-lean4.35.0/`](imo/lot-imo2023_p6-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2024_p1-lean4.35.0/`](imo/lot-imo2024_p1-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2024_p2-lean4.35.0/`](imo/lot-imo2024_p2-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2024_p3-lean4.35.0/`](imo/lot-imo2024_p3-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2024_p4-lean4.35.0/`](imo/lot-imo2024_p4-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2024_p5-lean4.35.0/`](imo/lot-imo2024_p5-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2024_p6-lean4.35.0/`](imo/lot-imo2024_p6-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2025_p1-lean4.35.0/`](imo/lot-imo2025_p1-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2025_p2-lean4.35.0/`](imo/lot-imo2025_p2-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2025_p3-lean4.35.0/`](imo/lot-imo2025_p3-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2025_p4-lean4.35.0/`](imo/lot-imo2025_p4-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2025_p5-lean4.35.0/`](imo/lot-imo2025_p5-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2025_p6-lean4.35.0/`](imo/lot-imo2025_p6-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2026_p1-lean4.33.0/`](imo/lot-imo2026_p1-lean4.33.0/) | `v4.33.0` |
| [`imo/lot-imo2026_p1-lean4.35.0/`](imo/lot-imo2026_p1-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2026_p2-lean4.33.0/`](imo/lot-imo2026_p2-lean4.33.0/) | `v4.33.0` |
| [`imo/lot-imo2026_p2-lean4.35.0/`](imo/lot-imo2026_p2-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2026_p3-lean4.35.0/`](imo/lot-imo2026_p3-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2026_p4-lean4.33.0/`](imo/lot-imo2026_p4-lean4.33.0/) | `v4.33.0` |
| [`imo/lot-imo2026_p4-lean4.35.0/`](imo/lot-imo2026_p4-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2026_p5-lean4.33.0/`](imo/lot-imo2026_p5-lean4.33.0/) | `v4.33.0` |
| [`imo/lot-imo2026_p5-lean4.35.0/`](imo/lot-imo2026_p5-lean4.35.0/) | `v4.35.0` |
| [`imo/lot-imo2026_p6-lean4.33.0/`](imo/lot-imo2026_p6-lean4.33.0/) | `v4.33.0` |
| [`imo/lot-imo2026_p6-lean4.35.0/`](imo/lot-imo2026_p6-lean4.35.0/) | `v4.35.0` |

### Preprints (`preprints/`)

Mathematical preprints (also hosted in their own repositories).

- [`preprints/proof-of-smale-conjecture-by-mcf/`](preprints/proof-of-smale-conjecture-by-mcf/) (also at [qinz1yang/EmbeddedSpheres](https://github.com/qinz1yang/EmbeddedSpheres)): *Contractibility of the space of embedded two-spheres in $\mathbb{R}^3$ via mean curvature flow* (preprint, version of 18 December 2026; [`embedded-spheres.pdf`](preprints/proof-of-smale-conjecture-by-mcf/embedded-spheres.pdf), [`embedded-spheres.tex`](preprints/proof-of-smale-conjecture-by-mcf/embedded-spheres.tex)).

### Ports of others' formalizations (`_ports/`)

Not original mathematical work of ours: each project under `_ports/<source>/<project>/` is an external public formalization or benchmark that we migrated to Lean `v4.36.0` (`Mathlib fc4f59e5`) or into a benchmark workspace, with Lean-level compatibility changes only (verified by both the Stock Lean 4 kernel and `nanoda`). Each carries its **own** upstream license: `LICENSE` is the upstream license (or states that upstream carries none), and `NOTICE` / `PROVENANCE.json` credit the upstream source and record our migration changes (`0` manual `.lean` edits on `hmz-migrate` ports). Nothing outside `_ports/` is covered by these licenses, and they do not cover the rest of this repository.

| Directory | Upstream | License | Our contribution (migration) |
|---|---|---|---|
| [`_ports/grh/lsernau-grh-lean4.36.0/`](_ports/grh/lsernau-grh-lean4.36.0/) | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) `72fead1`, readable edition (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib v4.36.0 |
| [`_ports/grh/lsernau-grh-compact-lean4.36.0/`](_ports/grh/lsernau-grh-compact-lean4.36.0/) | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) `72fead1`, compact edition (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib v4.36.0 |
| [`_ports/grh/alpoge-grh-lean4.36.0/`](_ports/grh/alpoge-grh-lean4.36.0/) | Levent Alpöge's GRH proof, `lean/` of the archive at [alpo.ge](https://alpo.ge/remark.pdf) (Lean v4.33.1) | **none** (upstream has no license; see its `LICENSE`) | ported to Lean v4.36.0 / Mathlib v4.36.0 |
| [`_ports/lean-eval/faltings-lean4.35.0/`](_ports/lean-eval/faltings-lean4.35.0/) | [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) `82a30cb` | Apache-2.0 | vendored into the Lean-Eval `faltings` workspace (Lean v4.35.0) |
| [`_ports/lean-eval/classification_finite_simple_groups-lean4.35.0/`](_ports/lean-eval/classification_finite_simple_groups-lean4.35.0/) | [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) `965a077` | Apache-2.0 | the Lean-Eval hole closed by importing CFSG's theorem (Lean v4.35.0) |
| [`_ports/anthropics/formal-math/isp-hilbert-spaces-lean4.36.0/`](_ports/anthropics/formal-math/isp-hilbert-spaces-lean4.36.0/) | [anthropics/formal-math](https://github.com/anthropics/formal-math) `6bb031d`, `isp-hilbert-spaces` | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/argumentcomputer/LSpec-lean4.36.0/`](_ports/argumentcomputer/LSpec-lean4.36.0/) | [argumentcomputer/LSpec](https://github.com/argumentcomputer/LSpec) `b12338b` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/emilyriehl/infinity-cosmos-lean4.36.0/`](_ports/emilyriehl/infinity-cosmos-lean4.36.0/) | [emilyriehl/infinity-cosmos](https://github.com/emilyriehl/infinity-cosmos) `d5b7e3c` (Lean v4.34.0-rc1) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/frenzymath/jixia-lean4.36.0/`](_ports/frenzymath/jixia-lean4.36.0/) | [frenzymath/jixia](https://github.com/frenzymath/jixia) `3a95084` (Lean v4.29.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/google-deepmind/miniF2F-lean4.36.0/`](_ports/google-deepmind/miniF2F-lean4.36.0/) | [google-deepmind/miniF2F](https://github.com/google-deepmind/miniF2F) `f0a20e1` (Lean v4.27.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/google/anneal-lean4.36.0/`](_ports/google/anneal-lean4.36.0/) | [google/anneal](https://github.com/google/anneal) `694bbfa`, `trusted/lean` (Lean v4.35.0) | BSD-2-Clause OR Apache-2.0 OR MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/google/lean-virtio-lean4.36.0/`](_ports/google/lean-virtio-lean4.36.0/) | [google/lean-virtio](https://github.com/google/lean-virtio) `b1c31c6` | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/jinshanmu/CrouzeixConjecture-lean4.36.0/`](_ports/jinshanmu/CrouzeixConjecture-lean4.36.0/) | [jinshanmu/CrouzeixConjecture](https://github.com/jinshanmu/CrouzeixConjecture) `f9d5c8d`, `Lean` (Lean v4.28.0) | **none** (upstream has no license; see its `LICENSE`) | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/leanprover/Pantograph-lean4.36.0/`](_ports/leanprover/Pantograph-lean4.36.0/) | [leanprover/Pantograph](https://github.com/leanprover/Pantograph) `6479c9b` (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/mortarsanjaya/IMOSLLean4-lean4.36.0/`](_ports/mortarsanjaya/IMOSLLean4-lean4.36.0/) | [mortarsanjaya/IMOSLLean4](https://github.com/mortarsanjaya/IMOSLLean4) `883b032` (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/classical_instanton_symbols-lean4.36.0/`](_ports/NousResearch/math-and-science/classical_instanton_symbols-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `classical_instanton_symbols` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/exceptional_instanton_symbols/e6-su6-sp1-instanton-elliptic-complex-lean4.36.0/`](_ports/NousResearch/math-and-science/exceptional_instanton_symbols/e6-su6-sp1-instanton-elliptic-complex-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `exceptional_instanton_symbols/e6-su6-sp1-instanton-elliptic-complex` (Lean v4.35.0) | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/exceptional_instanton_symbols/f4-spin9-instanton-obstruction-lean4.36.0/`](_ports/NousResearch/math-and-science/exceptional_instanton_symbols/f4-spin9-instanton-obstruction-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `exceptional_instanton_symbols/f4-spin9-instanton-obstruction` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/exceptional_instanton_symbols/g2-so4-instanton-obstruction-lean4.36.0/`](_ports/NousResearch/math-and-science/exceptional_instanton_symbols/g2-so4-instanton-obstruction-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `exceptional_instanton_symbols/g2-so4-instanton-obstruction` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/exceptional_instanton_symbols/spin10-u1-instanton-elliptic-complex-lean4.36.0/`](_ports/NousResearch/math-and-science/exceptional_instanton_symbols/spin10-u1-instanton-elliptic-complex-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `exceptional_instanton_symbols/spin10-u1-instanton-elliptic-complex` (Lean v4.35.0) | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/msrd_full_blocks_dim4_m2-lean4.36.0/`](_ports/NousResearch/math-and-science/msrd_full_blocks_dim4_m2-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `msrd_full_blocks_dim4_m2` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/nikolaevskiy_steady_roll_instability-lean4.36.0/`](_ports/NousResearch/math-and-science/nikolaevskiy_steady_roll_instability-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `nikolaevskiy_steady_roll_instability` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/post_seth_attention_spread_barrier-lean4.36.0/`](_ports/NousResearch/math-and-science/post_seth_attention_spread_barrier-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `post_seth_attention_spread_barrier` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-beyond-iso-lean4.36.0/`](_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-beyond-iso-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `primal_dual_clifford_t/pdc-dual-beyond-iso` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-parametric-gf2k-lean4.36.0/`](_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-parametric-gf2k-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `primal_dual_clifford_t/pdc-dual-parametric-gf2k` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-starter6-lean4.36.0/`](_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-starter6-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `primal_dual_clifford_t/pdc-dual-starter6` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-world-records-lean4.36.0/`](_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-dual-world-records-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `primal_dual_clifford_t/pdc-dual-world-records` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-primal-gf-extensions-lean4.36.0/`](_ports/NousResearch/math-and-science/primal_dual_clifford_t/pdc-primal-gf-extensions-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `primal_dual_clifford_t/pdc-primal-gf-extensions` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/rendezvous_k_sets-lean4.36.0/`](_ports/NousResearch/math-and-science/rendezvous_k_sets-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `rendezvous_k_sets` (Lean v4.35.0) | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/spectral_turan_icosahedron-lean4.36.0/`](_ports/NousResearch/math-and-science/spectral_turan_icosahedron-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `spectral_turan_icosahedron` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/NousResearch/math-and-science/spectral_wegner_3_over_sqrt2-lean4.36.0/`](_ports/NousResearch/math-and-science/spectral_wegner_3_over_sqrt2-lean4.36.0/) | [NousResearch/math-and-science](https://github.com/NousResearch/math-and-science) `0cd09ee`, `spectral_wegner_3_over_sqrt2` | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/openai/cdc-lean-lean4.36.0/`](_ports/openai/cdc-lean-lean4.36.0/) | [openai/cdc-lean](https://github.com/openai/cdc-lean) `577e9d9` (Lean v4.31.0) | **none** (upstream has no license; see its `LICENSE`) | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/openai/LongGapsBetweenPrimes-lean4.36.0/`](_ports/openai/LongGapsBetweenPrimes-lean4.36.0/) | [openai/LongGapsBetweenPrimes](https://github.com/openai/LongGapsBetweenPrimes) `03a1190` | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/PatrickMassot/GlimpseOfLean-lean4.36.0/`](_ports/PatrickMassot/GlimpseOfLean-lean4.36.0/) | [PatrickMassot/GlimpseOfLean](https://github.com/PatrickMassot/GlimpseOfLean) `7dc8169` (Lean v4.27.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/QECLean/QECLean-lean4.36.0/`](_ports/QECLean/QECLean-lean4.36.0/) | [QECLean/QECLean](https://github.com/QECLean/QECLean) `564bf7e` (Lean v4.36.0-rc2) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/rahul3613/ProofNet-lean4-lean4.36.0/`](_ports/rahul3613/ProofNet-lean4-lean4.36.0/) | [rahul3613/ProofNet-lean4](https://github.com/rahul3613/ProofNet-lean4) `6deae98` (Lean v4.20.0) | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/RemyDegenne/testing-lower-bounds-lean4.36.0/`](_ports/RemyDegenne/testing-lower-bounds-lean4.36.0/) | [RemyDegenne/testing-lower-bounds](https://github.com/RemyDegenne/testing-lower-bounds) `6c303c9` (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/rmorleysmith/fugue-formal-lean4.36.0/`](_ports/rmorleysmith/fugue-formal-lean4.36.0/) | [rmorleysmith/fugue-formal](https://github.com/rmorleysmith/fugue-formal) `16ea63e` (Lean v4.34.1) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/SAIRcompetition/equational-theories-lean-stage2-lean4.36.0/`](_ports/SAIRcompetition/equational-theories-lean-stage2-lean4.36.0/) | [SAIRcompetition/equational-theories-lean-stage2](https://github.com/SAIRcompetition/equational-theories-lean-stage2) `817a465` | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/trishullab/clever-lean4.36.0/`](_ports/trishullab/clever-lean4.36.0/) | [trishullab/clever](https://github.com/trishullab/clever) `8348039`, `src/lean4` (Lean v4.27.0) | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/ulfjack/ryu-lean4.36.0/`](_ports/ulfjack/ryu-lean4.36.0/) | [ulfjack/ryu](https://github.com/ulfjack/ryu) `4c0618b` (Lean v4.27.0-rc1) | Apache-2.0 OR BSL-1.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/vltanh/lean4-fixed-point-lean4.36.0/`](_ports/vltanh/lean4-fixed-point-lean4.36.0/) | [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point) `5f650f0` (Lean v4.36.0-rc2) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |
| [`_ports/yangky11/miniF2F-lean4-lean4.36.0/`](_ports/yangky11/miniF2F-lean4-lean4.36.0/) | [yangky11/miniF2F-lean4](https://github.com/yangky11/miniF2F-lean4) `5746b7d` (Lean v4.24.0) | MIT | ported to Lean v4.36.0 / Mathlib `fc4f59e5` by `hmz-migrate` (Stock Lean 4 + NanoDa verified) |

## Quick Verification

In any problem directory (`erdos/<problem>` or `openai/<problem>`):
```bash
lake exe cache get
lake build Solution   # or `lake build` for erdos_352
```

For an individual PutnamBench file (after installing Elan):

```bash
cd putnam/putnambench-lean4.27.0
lake exe cache get
lake env lean 1962/Putnam1962A1.lean
```
