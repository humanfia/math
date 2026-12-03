import Submission.Lib.BR3FiniteCore.Floor
import Submission.Lib.BR3FiniteCore.Products
import Submission.Lib.BR3FiniteCore.Proj
import Submission.Lib.BR3FiniteCore.ProjBuild
import Submission.Lib.BR3FiniteCore.Shear

/-!
# Finite cores with simultaneous floors, and projection tests

Adapted from: here:o103
Written by session x0379 (Mathlib only), for the paper's finite cores:
Lemma "simultaneous replacement by actual marginals" (Section 2) and the
"finite core for a point–parameter law" (Section 7).

* `Floor`: `exists_floor_restriction` deletes every observation fiber whose
  retained mass is positive but below `δ` times a reference weight; each fiber
  is charged once, so the loss is at most `δ` times the number of observations.
* `Products`: `likelihood_tail` (log-likelihood Markov bound, `(KL+1)/v`);
  `pair_product_of_floors` and `coord_product_of_floors` (products with the
  actual retained marginals, the repeated label not counted again);
  `prefix_ratio_of_floors` (retained/original conditional masses of a nested
  child lie in `[δ, δ⁻¹]`); `tuple_product_of_floors` (products against
  arbitrary comparison weights become products of the actual retained
  marginals: the marginal-core consequence).
* `Proj`: `ProjHyp` (the PROJ hypothesis of the problem's tree, verbatim),
  `ProjConfig`, `rate_of_projConfigs` (arbitrarily fine configurations with
  vanishing loss give `min(1,d,(d+s)/2) ≤ e`), `transfer_of_chain`.
* `ProjBuild`: `projConfig_of_law` (a finite point–label law with a pair
  comparison against its actual marginals, Frostman bounds and per-label
  projection-bin counts is a projection configuration).
* `Shear`: `square_frostman_of_label_products` (per-label product domination
  of `X` and `Y + cX` with per-label Frostman marginals gives a Frostman bound
  of dimension `x + y` for the pre-label point `(X, Y)` when `|c| ≤ 1`).
-/
