import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_simply_connected_cw_comparison.M1Approximation
import Submission.Obl.hs304_simply_connected_cw_comparison.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.hs304_simply_connected_cw_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_simply_connected_cw_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_simply_connected_cw_comparison/`
belong to this obligation.
-/

theorem Submission.hs304_simply_connected_cw_comparison : ∀ (Y : Type) [TopologicalSpace Y], SimplyConnectedSpace Y → ∃ (W : TopCat.{0}) (_ : Topology.CWComplex (Set.univ : Set W)), T2Space W ∧ SimplyConnectedSpace W ∧ (∀ k : ℕ, 0 < k → Nonempty (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj W)) ≃ₗ[ℤ] ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))))) ∧ ∀ (r : ℕ) (y : Y), ∃ w : W, Nonempty (HomotopyGroup.Pi (r + 2) W w ≃* HomotopyGroup.Pi (r + 2) Y y) := by
  intro Y _ hY
  letI : SimplyConnectedSpace Y := hY
  let Z := TopCat.of Y
  letI := Submission.Obl.hs304_simply_connected_cw_comparison.M1.modelCWComplex Z
  letI := Submission.Obl.hs304_simply_connected_cw_comparison.M1.model_t2Space Z
  exact Submission.Obl.hs304_simply_connected_cw_comparison.conclusion_of_cellularModel
    (Submission.Obl.hs304_simply_connected_cw_comparison.M1.model Z)
    (Submission.Obl.hs304_simply_connected_cw_comparison.M1.evaluation Z).hom
    (Submission.Obl.hs304_simply_connected_cw_comparison.M1.skeleton Z)
    (Submission.Obl.hs304_simply_connected_cw_comparison.M1.model_cellularModel Z)
