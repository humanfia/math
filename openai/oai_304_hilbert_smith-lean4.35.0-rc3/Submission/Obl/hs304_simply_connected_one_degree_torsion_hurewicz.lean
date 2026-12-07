import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz.CoverStep

/-!
# `Submission.hs304_simply_connected_one_degree_torsion_hurewicz`

Finite connected-cover induction reduces torsion lower homotopy to actual
lower vanishing. Integral Hurewicz and flat rational coefficient change finish.
The cover step uses CW and Postnikov comparison together with torsion EM
acyclicity and rational homology comparison over an acyclic base.
-/

open Submission.Obl.hs304_simply_connected_one_degree_torsion_hurewicz in
theorem Submission.hs304_simply_connected_one_degree_torsion_hurewicz : ∀ (Z : Type) [TopologicalSpace Z], SimplyConnectedSpace Z → ∀ n : ℕ, (∀ k : ℕ, k < n → ∀ (z : Z) (a : HomotopyGroup.Pi (k + 2) Z z), IsOfFinOrder a) → Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (n + 2)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of Z)) → ∀ (z : Z) (a : HomotopyGroup.Pi (n + 2) Z z), IsOfFinOrder a := by
  intro Z _ hZ n ht hQ z a
  letI := hZ
  exact torsion_hurewicz_of_cover_step torsion_cover_step Z n ht hQ z a
