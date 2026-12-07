# humanfia/math

Machine-checked mathematical proofs formalized in Lean 4.

## Contents

### Erdős Problems (`erdos/`)

| Problem | Directory | Result | Toolchain | Verification |
|---|---|---|---|---|
| [Erdős Problem #197](erdos/erdos_197/README.md) | `erdos/erdos_197/` | Disproof: `ℕ` cannot be partitioned into two sets each admitting a permutation without monotone 3-term arithmetic progressions (`erdos_197` in `Challenge.lean` / `Solution.lean`). | Lean `v4.36.0` + Mathlib (`fc4f59e5`) | 323 `.lean` files, 0 `sorry`, 0 `native_decide`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`), verified by both Lean 4 kernel and `nanoda`. |
| [Erdős Problem #352](erdos/erdos_352/README.md) | `erdos/erdos_352/` | Proof: there is an absolute constant $C > 0$ such that every measurable planar set $A \subseteq \mathbb{R}^2$ avoiding triangles of area $a > 0$ satisfies $|A| \le Ca$; in particular every measurable planar set of large enough measure contains a unit-area triangle. | Lean `v4.35.0-rc3` + Mathlib `v4.35.0-rc3` | 109 `.lean` files, 0 `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). |

### OpenAI Math Problems (`openai/`)

Eight Lean 4 formal proofs from our `hmzprover/lean-check-24` verified proof collection (all Lean `v4.35.0-rc3`). Where a problem also has an earlier version here, its directory carries the Lean version as a suffix:

| Problem | Directory | Lean Files |
|---|---|--:|
| OAI #074 — Kakeya Conjecture in 4 Dimensions | [`openai/oai_074_kakeya_four_dimensions/`](openai/oai_074_kakeya_four_dimensions/README.md) | 10,278 |
| OAI #078 — Bochner–Riesz Conjecture in $\mathbb{R}^3$ | [`openai/oai_078_bochner_riesz_three/`](openai/oai_078_bochner_riesz_three/README.md) | 3,413 |
| OAI #101 — Simplex Isotropic Constant | [`openai/oai_101_simplex_isotropic_constant-lean4.35.0-rc3/`](openai/oai_101_simplex_isotropic_constant-lean4.35.0-rc3/README.md) | 688 |
| OAI #259 — Group Without Fixed Price | [`openai/oai_259_group_without_fixed_price-lean4.35.0-rc3/`](openai/oai_259_group_without_fixed_price-lean4.35.0-rc3/README.md) | 302 |
| OAI #284 — Quartic Randomized vs. Quantum Query Separation | [`openai/oai_284_quartic_randomized_quantum_query-lean4.35.0-rc3/`](openai/oai_284_quartic_randomized_quantum_query-lean4.35.0-rc3/README.md) | 299 |
| OAI #304 — Hilbert–Smith Conjecture (Every Finite Dimension) | [`openai/oai_304_hilbert_smith/`](openai/oai_304_hilbert_smith/README.md) | 3,115 |
| OAI #332 — Metric Markov Cotype $L^1$ | [`openai/oai_332_metric_markov_cotype_l1-lean4.35.0-rc3/`](openai/oai_332_metric_markov_cotype_l1-lean4.35.0-rc3/README.md) | 17 |
| OAI #377 — $\infty$-Harmonic Functions $C^{1,\alpha}$ Regularity | [`openai/oai_377_infinity_harmonic_c1alpha/`](openai/oai_377_infinity_harmonic_c1alpha/README.md) | 259 |

Earlier versions of the same proofs, on Lean `v4.33.0` (the roots before the port to `v4.35.0-rc3`):

- [`openai/oai_259_group_without_fixed_price-lean4.33.0/`](openai/oai_259_group_without_fixed_price-lean4.33.0/)
- [`openai/oai_284_quartic_randomized_quantum_query-lean4.33.0/`](openai/oai_284_quartic_randomized_quantum_query-lean4.33.0/)
- [`openai/oai_332_metric_markov_cotype_l1-lean4.33.0/`](openai/oai_332_metric_markov_cotype_l1-lean4.33.0/)

### PutnamBench (`putnambench/`)

672 Lean files from the `Putnam-bench-verified/` folder of
[`humanfia-lab/putnam`](https://huggingface.co/datasets/humanfia-lab/putnam/tree/9d1ab43046b7f0671e3590b7451527d374bdf6ef/Putnam-bench-verified),
organized by year (1962–2025), with their original contents preserved.
Uses Lean `v4.27.0` and Mathlib `v4.27.0` (`a3a10db0`).
Two upstream files (`Putnam1974B1.lean` and `Putnam2013A5.lean`) contain `sorry`;
the source folder's name does not imply that every file is a complete proof.
See [the PutnamBench README](putnambench/README.md) for download reproduction,
integrity checks, and commands to check one or all files.

### Lean-Eval problems (`lean-eval/`)

Solutions to problems of the [Lean-Eval](https://github.com/leanprover/lean-eval) benchmark, each a complete Lean-Eval workspace (trusted files `Challenge.lean`, `Solution.lean`, `WorkspaceTest.lean` from the benchmark; the proof in `Submission.lean` and `Submission/`). Also published in [`humanfia-lab/lean-eval-source`](https://huggingface.co/datasets/humanfia-lab/lean-eval-source). A problem with more than one Lean version has one directory per version, `<problem>-lean<version>`. Build with `lake exe cache get && lake build`.

203 workspaces:

| Directory | Lean |
|---|---|
| [`lean-eval/H1_not_closedComplemented-lean4.32.0-rc1/`](lean-eval/H1_not_closedComplemented-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/abel_ruffini-lean4.32.0-rc1/`](lean-eval/abel_ruffini-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/abel_ruffini-lean4.36.0/`](lean-eval/abel_ruffini-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/alternating_sign_matrix_count-lean4.32.0-rc1/`](lean-eval/alternating_sign_matrix_count-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/alternating_sign_matrix_count-lean4.32.2/`](lean-eval/alternating_sign_matrix_count-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/anosov_bowen_shadowing-lean4.32.0-rc1/`](lean-eval/anosov_bowen_shadowing-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/balanceable_bounded_partitions-lean4.32.0-rc1/`](lean-eval/balanceable_bounded_partitions-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/banach_alaoglu_bourbaki-lean4.32.0-rc1/`](lean-eval/banach_alaoglu_bourbaki-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/banach_alaoglu_bourbaki-lean4.36.0/`](lean-eval/banach_alaoglu_bourbaki-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/bauer_extreme_point_uniqueness-lean4.32.0-rc1/`](lean-eval/bauer_extreme_point_uniqueness-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/bauer_extreme_point_uniqueness-lean4.36.0/`](lean-eval/bauer_extreme_point_uniqueness-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/bezout_projective_multiplicity-lean4.32.0-rc1/`](lean-eval/bezout_projective_multiplicity-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/boone_higman_embedding-lean4.32.0-rc1/`](lean-eval/boone_higman_embedding-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/boone_higman_simple-lean4.32.0-rc1/`](lean-eval/boone_higman_simple-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brauer_character_in_cyclotomic-lean4.32.0-rc1/`](lean-eval/brauer_character_in_cyclotomic-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brauer_character_in_cyclotomic-lean4.36.0/`](lean-eval/brauer_character_in_cyclotomic-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/brauer_fowler-lean4.32.0-rc1/`](lean-eval/brauer_fowler-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brouwer_fixed_point-lean4.32.0-rc1/`](lean-eval/brouwer_fixed_point-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/brun_constant_converges-lean4.32.0-rc1/`](lean-eval/brun_constant_converges-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/bvp_comparison-lean4.32.0-rc1/`](lean-eval/bvp_comparison-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cauchy_kovalevskaya-lean4.32.0-rc1/`](lean-eval/cauchy_kovalevskaya-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/chebyshev_sign_change-lean4.32.0-rc1/`](lean-eval/chebyshev_sign_change-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/choquet_representation_theorem-lean4.32.0-rc1/`](lean-eval/choquet_representation_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/ci_regenerate_main_check-lean4.32.0-rc1/`](lean-eval/ci_regenerate_main_check-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/ci_regenerate_main_check-lean4.36.0/`](lean-eval/ci_regenerate_main_check-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/commProb_closed-lean4.32.0-rc1/`](lean-eval/commProb_closed-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/compact_group_semisimple-lean4.32.0-rc1/`](lean-eval/compact_group_semisimple-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/compact_group_semisimple-lean4.36.0/`](lean-eval/compact_group_semisimple-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/contractibleSpace_houseWithTwoRooms-lean4.32.0-rc1/`](lean-eval/contractibleSpace_houseWithTwoRooms-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/contractibleSpace_houseWithTwoRooms-lean4.36.0/`](lean-eval/contractibleSpace_houseWithTwoRooms-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/cubic_decay_asymptotic-lean4.32.0-rc1/`](lean-eval/cubic_decay_asymptotic-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.0-rc1/`](lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.2/`](lean-eval/cyclotomic_integer_house_between_two_and_76_33-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/cyclotomic_integer_house_le_two-lean4.32.0-rc1/`](lean-eval/cyclotomic_integer_house_le_two-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/darboux-lean4.32.0-rc1/`](lean-eval/darboux-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/def_hole_example-lean4.32.0-rc1/`](lean-eval/def_hole_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/def_hole_example-lean4.36.0/`](lean-eval/def_hole_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/dehn_sommerville-lean4.32.0-rc1/`](lean-eval/dehn_sommerville-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/dirichlet_eigenvalues_eq_nat_sq-lean4.32.0-rc1/`](lean-eval/dirichlet_eigenvalues_eq_nat_sq-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/dvd_card_connectedComponent_markoffGraph-lean4.32.0-rc1/`](lean-eval/dvd_card_connectedComponent_markoffGraph-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/e8_irrep_tensor_square_decomp/`](lean-eval/e8_irrep_tensor_square_decomp/) | `v4.32.0-rc1` |
| [`lean-eval/entropy_dimension_lyapunov-lean4.32.0-rc1/`](lean-eval/entropy_dimension_lyapunov-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/euler_lagrange_equation-lean4.32.0-rc1/`](lean-eval/euler_lagrange_equation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_chiral_knot-lean4.32.0-rc1/`](lean-eval/exists_chiral_knot-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_complementary_polynomial_on_unit_circle-lean4.32.0-rc1/`](lean-eval/exists_complementary_polynomial_on_unit_circle-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_nonisotopic_knots-lean4.32.0-rc1/`](lean-eval/exists_nonisotopic_knots-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/exists_nonisotopic_link-lean4.32.0-rc1/`](lean-eval/exists_nonisotopic_link-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/families_of_maps_b01-lean4.32.0-rc1/`](lean-eval/families_of_maps_b01-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fang_xia_tiling_partition_transitive-lean4.32.0-rc1/`](lean-eval/fang_xia_tiling_partition_transitive-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fang_xia_tiling_partition_transitive-lean4.36.0/`](lean-eval/fang_xia_tiling_partition_transitive-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fary_milnor-lean4.32.0-rc1/`](lean-eval/fary_milnor-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fatou_julia_dichotomy-lean4.32.0-rc1/`](lean-eval/fatou_julia_dichotomy-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/finite_graph_ramsey_theorem-lean4.32.0-rc1/`](lean-eval/finite_graph_ramsey_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/finite_graph_ramsey_theorem-lean4.36.0/`](lean-eval/finite_graph_ramsey_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow-lean4.32.0-rc1/`](lean-eval/finite_group_isSolvable_of_card_eq_prime_pow_mul_prime_pow-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fourier_dirichlet_fejer-lean4.32.0-rc1/`](lean-eval/fourier_dirichlet_fejer-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fourier_dirichlet_fejer-lean4.36.0/`](lean-eval/fourier_dirichlet_fejer-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/fraser_kakeya_fourier_decay-lean4.32.0-rc1/`](lean-eval/fraser_kakeya_fourier_decay-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/frobenius_group_determinant-lean4.32.0-rc1/`](lean-eval/frobenius_group_determinant-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/frobenius_kernel_isNormal-lean4.32.0-rc1/`](lean-eval/frobenius_kernel_isNormal-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/fundamental_topos_theory-lean4.32.0-rc1/`](lean-eval/fundamental_topos_theory-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/furstenberg_topological-lean4.32.0-rc1/`](lean-eval/furstenberg_topological-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/furstenberg_topological-lean4.36.0/`](lean-eval/furstenberg_topological-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/gauss_wantzel_constructible_polygon-lean4.32.0-rc1/`](lean-eval/gauss_wantzel_constructible_polygon-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/gauss_wantzel_constructible_polygon-lean4.36.0/`](lean-eval/gauss_wantzel_constructible_polygon-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/glAction_range_eq_centralizer_symAction-lean4.32.0-rc1/`](lean-eval/glAction_range_eq_centralizer_symAction-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/gleason_theorem_finite-lean4.32.0-rc1/`](lean-eval/gleason_theorem_finite-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/gleason_theorem_separable-lean4.32.2/`](lean-eval/gleason_theorem_separable-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/golod_shafarevich_inequality-lean4.32.0-rc1/`](lean-eval/golod_shafarevich_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/halmos_generic_weak_mixing-lean4.32.0-rc1/`](lean-eval/halmos_generic_weak_mixing-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hausdorff_absolute_continuity-lean4.32.0-rc1/`](lean-eval/hausdorff_absolute_continuity-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hausdorff_hildebrandt_schoenberg-lean4.32.0-rc1/`](lean-eval/hausdorff_hildebrandt_schoenberg-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hausdorff_positivity_criterion-lean4.32.0-rc1/`](lean-eval/hausdorff_positivity_criterion-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/heat_kernel_solves_heat_equation-lean4.32.0-rc1/`](lean-eval/heat_kernel_solves_heat_equation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/higman_infinite_simple-lean4.32.0-rc1/`](lean-eval/higman_infinite_simple-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hippocrates_lunes-lean4.32.0-rc1/`](lean-eval/hippocrates_lunes-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hippocrates_lunes-lean4.36.0/`](lean-eval/hippocrates_lunes-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/hopf_umlaufsatz-lean4.32.0-rc1/`](lean-eval/hopf_umlaufsatz-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/hurewicz_h1_abelianization-lean4.32.0-rc1/`](lean-eval/hurewicz_h1_abelianization-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/instance_hole_example-lean4.32.0-rc1/`](lean-eval/instance_hole_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/instance_hole_example-lean4.36.0/`](lean-eval/instance_hole_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/irreducible_nonnegative_matrix_has_positive_eigenvector_at_spectralRadius-lean4.32.0-rc1/`](lean-eval/irreducible_nonnegative_matrix_has_positive_eigenvector_at_spectralRadius-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/isoperimetric_inequality-lean4.32.0-rc1/`](lean-eval/isoperimetric_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/jordan_brouwer-lean4.32.0-rc1/`](lean-eval/jordan_brouwer-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/jordan_curve-lean4.32.0-rc1/`](lean-eval/jordan_curve-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/jordan_normal_form-lean4.32.0-rc1/`](lean-eval/jordan_normal_form-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/kakutani_fixed_point-lean4.32.0-rc1/`](lean-eval/kakutani_fixed_point-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/kam_invariant_curve-lean4.32.0-rc1/`](lean-eval/kam_invariant_curve-lean4.32.0-rc1/) | `v4.32.0-rc1` |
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
| [`lean-eval/lidskii_last-lean4.32.0-rc1/`](lean-eval/lidskii_last-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lidskii_last-lean4.36.0/`](lean-eval/lidskii_last-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lindemann-lean4.32.0-rc1/`](lean-eval/lindemann-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lindemann_weierstrass-lean4.32.0-rc1/`](lean-eval/lindemann_weierstrass-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/linear_ode_asymptotic_stability-lean4.32.0-rc1/`](lean-eval/linear_ode_asymptotic_stability-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/linear_ode_asymptotic_stability-lean4.36.0/`](lean-eval/linear_ode_asymptotic_stability-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/liouville_arnold-lean4.32.0-rc1/`](lean-eval/liouville_arnold-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/list_append_singleton_length-lean4.32.0-rc1/`](lean-eval/list_append_singleton_length-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/list_append_singleton_length-lean4.36.0/`](lean-eval/list_append_singleton_length-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/lp_maximum_principle-lean4.32.0-rc1/`](lean-eval/lp_maximum_principle-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/lp_maximum_principle-lean4.36.0/`](lean-eval/lp_maximum_principle-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/margulis_ruelle-lean4.32.0-rc1/`](lean-eval/margulis_ruelle-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mem_convexHull_finset_extremePoints_of_mem_compact_convex-lean4.32.0-rc1/`](lean-eval/mem_convexHull_finset_extremePoints_of_mem_compact_convex-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mergelyan_theorem-lean4.32.0-rc1/`](lean-eval/mergelyan_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/monge_kantorovich-lean4.32.0-rc1/`](lean-eval/monge_kantorovich-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/moran_equality_affine-lean4.32.0-rc1/`](lean-eval/moran_equality_affine-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/moran_equality_affine-lean4.36.0/`](lean-eval/moran_equality_affine-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/morley_theorem-lean4.32.0-rc1/`](lean-eval/morley_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/morley_theorem-lean4.36.0/`](lean-eval/morley_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mountain_pass-lean4.32.0-rc1/`](lean-eval/mountain_pass-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mountain_pass-lean4.36.0/`](lean-eval/mountain_pass-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.32.0-rc1/`](lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.36.0/`](lean-eval/mulCayley_connected_iff_closure_eq_top-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/multi_hole_helpers_example-lean4.32.0-rc1/`](lean-eval/multi_hole_helpers_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/multi_hole_helpers_example-lean4.36.0/`](lean-eval/multi_hole_helpers_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/nash_equilibrium_exists-lean4.32.0-rc1/`](lean-eval/nash_equilibrium_exists-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/noncomputable_hole_example-lean4.32.0-rc1/`](lean-eval/noncomputable_hole_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/noncomputable_hole_example-lean4.36.0/`](lean-eval/noncomputable_hole_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/nonlinear_three_manifold_group-lean4.32.0-rc1/`](lean-eval/nonlinear_three_manifold_group-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/normal_spectral_theorem-lean4.32.0-rc1/`](lean-eval/normal_spectral_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/normal_spectral_theorem-lean4.36.0/`](lean-eval/normal_spectral_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/novikov_unsolvable-lean4.32.0-rc1/`](lean-eval/novikov_unsolvable-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/nyquist_shannon_sampling-lean4.32.0-rc1/`](lean-eval/nyquist_shannon_sampling-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/oppenheim_inequality-lean4.32.0-rc1/`](lean-eval/oppenheim_inequality-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/ornstein_weiss_rokhlin-lean4.32.0-rc1/`](lean-eval/ornstein_weiss_rokhlin-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/parallel_postulate_independent-lean4.32.0-rc1/`](lean-eval/parallel_postulate_independent-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pascal-lean4.32.0-rc1/`](lean-eval/pascal-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pascal-lean4.36.0/`](lean-eval/pascal-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/peano_existence-lean4.32.0-rc1/`](lean-eval/peano_existence-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/peano_existence-lean4.36.0/`](lean-eval/peano_existence-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/pell_solution_convergent-lean4.32.0-rc1/`](lean-eval/pell_solution_convergent-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pell_solution_convergent-lean4.36.0/`](lean-eval/pell_solution_convergent-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/permute_to_unimodal-lean4.32.0-rc1/`](lean-eval/permute_to_unimodal-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pesin_formula-lean4.32.0-rc1/`](lean-eval/pesin_formula-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pi1_circle_mulEquiv_int-lean4.32.0-rc1/`](lean-eval/pi1_circle_mulEquiv_int-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pi3_sphere_two_mulEquiv_int-lean4.32.0-rc1/`](lean-eval/pi3_sphere_two_mulEquiv_int-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pick-lean4.32.0-rc1/`](lean-eval/pick-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.0-rc1/`](lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.2/`](lean-eval/pin_sphere_n_mulEquiv_int-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/platonic_classification-lean4.32.0-rc1/`](lean-eval/platonic_classification-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/platonic_classification-lean4.32.2/`](lean-eval/platonic_classification-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/poincare_bendixson-lean4.32.0-rc1/`](lean-eval/poincare_bendixson-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/poincare_siegel_linearisation-lean4.32.0-rc1/`](lean-eval/poincare_siegel_linearisation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/posSemidef_map_exp-lean4.32.0-rc1/`](lean-eval/posSemidef_map_exp-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/posSemidef_map_exp-lean4.36.0/`](lean-eval/posSemidef_map_exp-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/radon_transform_inversion-lean4.32.0-rc1/`](lean-eval/radon_transform_inversion-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/radon_transform_inversion-lean4.36.0/`](lean-eval/radon_transform_inversion-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/regular_value_ae-lean4.32.0-rc1/`](lean-eval/regular_value_ae-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/riesz_brothers_theorem-lean4.32.0-rc1/`](lean-eval/riesz_brothers_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/rising_sun_lemma-lean4.32.0-rc1/`](lean-eval/rising_sun_lemma-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/rising_sun_lemma-lean4.36.0/`](lean-eval/rising_sun_lemma-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/rokhlin_lemma-lean4.32.0-rc1/`](lean-eval/rokhlin_lemma-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/rokhlin_lemma-lean4.36.0/`](lean-eval/rokhlin_lemma-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/rouche_zero_count_eq-lean4.32.0-rc1/`](lean-eval/rouche_zero_count_eq-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/runge_theorem-lean4.32.0-rc1/`](lean-eval/runge_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/runge_theorem-lean4.36.0/`](lean-eval/runge_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sard_theorem-lean4.32.0-rc1/`](lean-eval/sard_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sard_theorem-lean4.36.0/`](lean-eval/sard_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/schauder_fixed_point-lean4.32.0-rc1/`](lean-eval/schauder_fixed_point-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/schlafli_classification-lean4.32.0-rc1/`](lean-eval/schlafli_classification-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/schlafli_classification-lean4.32.2/`](lean-eval/schlafli_classification-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/semilinear_poisson_radial_symmetry-lean4.32.0-rc1/`](lean-eval/semilinear_poisson_radial_symmetry-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/shannon_capacity_pentagon-lean4.32.0-rc1/`](lean-eval/shannon_capacity_pentagon-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/shannon_capacity_pentagon-lean4.36.0/`](lean-eval/shannon_capacity_pentagon-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/sobolev_embedding_morrey-lean4.32.0-rc1/`](lean-eval/sobolev_embedding_morrey-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/solvable_by_radicals_converse-lean4.32.0-rc1/`](lean-eval/solvable_by_radicals_converse-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/stable_unstable_manifolds-lean4.32.0-rc1/`](lean-eval/stable_unstable_manifolds-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/strong_mason_conjecture-lean4.32.2/`](lean-eval/strong_mason_conjecture-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/strong_subadditivity-lean4.32.0-rc1/`](lean-eval/strong_subadditivity-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sturm-lean4.32.0-rc1/`](lean-eval/sturm-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/sturm_separation-lean4.32.0-rc1/`](lean-eval/sturm_separation-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.32.0-rc1/`](lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.36.0/`](lean-eval/substInv_X_sub_X_sq_eq_catalan-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/symAction_range_eq_centralizer_glAction-lean4.32.0-rc1/`](lean-eval/symAction_range_eq_centralizer_glAction-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/symplectic_matrix_det-lean4.32.0-rc1/`](lean-eval/symplectic_matrix_det-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/symplectic_matrix_det-lean4.36.0/`](lean-eval/symplectic_matrix_det-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/trace_cayley_hamilton_newton-lean4.32.0-rc1/`](lean-eval/trace_cayley_hamilton_newton-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/trace_cayley_hamilton_newton-lean4.36.0/`](lean-eval/trace_cayley_hamilton_newton-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/turing_recursive_equiv-lean4.32.0-rc1/`](lean-eval/turing_recursive_equiv-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/tverberg_theorem-lean4.32.0-rc1/`](lean-eval/tverberg_theorem-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/tverberg_theorem-lean4.36.0/`](lean-eval/tverberg_theorem-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/two_plus_two-lean4.32.0-rc1/`](lean-eval/two_plus_two-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/two_plus_two-lean4.36.0/`](lean-eval/two_plus_two-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/unit_distance_upper_bound-lean4.32.0-rc1/`](lean-eval/unit_distance_upper_bound-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/unit_distance_upper_bound-lean4.32.2/`](lean-eval/unit_distance_upper_bound-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/variable_binder_example-lean4.32.0-rc1/`](lean-eval/variable_binder_example-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/variable_binder_example-lean4.36.0/`](lean-eval/variable_binder_example-lean4.36.0/) | `v4.36.0` |
| [`lean-eval/vonNeumann_doubleCommutant_tfae-lean4.32.0-rc1/`](lean-eval/vonNeumann_doubleCommutant_tfae-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/wallpaper_groups_17-lean4.32.0-rc1/`](lean-eval/wallpaper_groups_17-lean4.32.0-rc1/) | `v4.32.0-rc1` |
| [`lean-eval/wallpaper_groups_17-lean4.32.2/`](lean-eval/wallpaper_groups_17-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wiener_atom_detection-lean4.32.2/`](lean-eval/wiener_atom_detection-lean4.32.2/) | `v4.32.2` |
| [`lean-eval/wiener_inverse_closed-lean4.32.2/`](lean-eval/wiener_inverse_closed-lean4.32.2/) | `v4.32.2` |

### Differential geometry library (`geometrization/`)

The `DifferentialGeometry` library (also at [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry)), used by the Poincaré-conjecture proofs.

- [`geometrization/differential-geometry/`](geometrization/differential-geometry/) (Lean `v4.35.0-rc3`)

### Simon's Geometric Measure Theory (`simon-gmt/`)

Chapters of L. Simon, *Introduction to Geometric Measure Theory*, one workspace per chapter (also at [ZhengyangZhang06/gmt-formalize](https://github.com/ZhengyangZhang06/gmt-formalize)).

- [`simon-gmt/ch01/`](simon-gmt/ch01/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch02/`](simon-gmt/ch02/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch03/`](simon-gmt/ch03/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch04/`](simon-gmt/ch04/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch05/`](simon-gmt/ch05/) (Lean `v4.35.0-rc3`)
- [`simon-gmt/ch08/`](simon-gmt/ch08/) (Lean `v4.35.0-rc3`)

### Quantum information and quantum algorithms (`quantum/`)

The QIT and QAlg benchmarks with their proofs (also at [humanfia/lean-qit-qlg](https://github.com/humanfia/lean-qit-qlg) and the Hugging Face datasets `humanfia-lab/QIT`, `humanfia-lab/QAlg`).

- [`quantum/qalg/`](quantum/qalg/) (Lean `v4.31.0`)
- [`quantum/qit/`](quantum/qit/) (Lean `v4.30.0`)

### IMO 2026 (`imo/`)

IMO 2026 statements and proofs (also at [humanfia/imo2026](https://github.com/humanfia/imo2026) and `humanfia-lab/IMO2026`).

- [`imo/imo2026/`](imo/imo2026/) (Lean `v4.31.0`)

### Ports of others' formalizations (`_ports/`)

Not original work of ours: each project under `_ports/<source>/<project>/` is someone else's proof that we carried to another Lean / Mathlib version or into a benchmark workspace, with Lean-level changes only. Each carries its **own** license: `LICENSE` is the upstream license (or says there is none), and `NOTICE` names the upstream source and lists our changes. Nothing outside `_ports/` is covered by these licenses, and they do not cover the rest of this repository.

| Directory | Upstream | License | Our change |
|---|---|---|---|
| [`_ports/grh/lsernau-grh/`](_ports/grh/lsernau-grh/) | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) `72fead1`, readable edition (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib v4.36.0 |
| [`_ports/grh/lsernau-grh-compact/`](_ports/grh/lsernau-grh-compact/) | [lsernau/grh-lean](https://github.com/lsernau/grh-lean) `72fead1`, compact edition (Lean v4.35.0) | Apache-2.0 | ported to Lean v4.36.0 / Mathlib v4.36.0 |
| [`_ports/grh/alpoge-grh/`](_ports/grh/alpoge-grh/) | Levent Alpöge's GRH proof, `lean/` of the archive at [alpo.ge](https://alpo.ge/remark.pdf) (Lean v4.33.1) | **none** (upstream has no license; see its `LICENSE`) | ported to Lean v4.36.0 / Mathlib v4.36.0 |
| [`_ports/lean-eval/faltings/`](_ports/lean-eval/faltings/) | [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell) `82a30cb` | Apache-2.0 | vendored into the Lean-Eval `faltings` workspace (Lean v4.35.0) |
| [`_ports/lean-eval/classification_finite_simple_groups/`](_ports/lean-eval/classification_finite_simple_groups/) | [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) `965a077` | Apache-2.0 | the Lean-Eval hole closed by importing CFSG's theorem (Lean v4.35.0) |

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
