import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.CellularModelComparison
import Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.ModelComparison
import Submission.Obl.hs304_cw_universal_cover_exists
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

/-!
# `Submission.hs304_torsion_pi1_fiber_cover_comparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_torsion_pi1_fiber_cover_comparison/`
belong to this obligation.
-/

theorem Submission.hs304_torsion_pi1_fiber_cover_comparison : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], SimplyConnectedSpace X → SimplyConnectedSpace Y → ∀ (f : ContinuousMap X Y) (x : X), (∀ (z : { p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }) (a : HomotopyGroup.Pi 1 ({ p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }) z), IsOfFinOrder a) → ∃ W : TopCat.{0}, SimplyConnectedSpace W ∧ (∀ q : ℕ, Nonempty ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (W)) ≃ₗ[ℚ] (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of ({ p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }))))) ∧ ∀ (r : ℕ) (z : { p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }), ∃ w : W, Nonempty (HomotopyGroup.Pi (r + 2) W w ≃* HomotopyGroup.Pi (r + 2) ({ p : X × ContinuousMap ↥unitInterval Y // p.2 0 = f p.1 ∧ p.2 1 = f x }) z) := by
  classical
  intro X Y _ _ hX hY f x htorsion
  letI : SimplyConnectedSpace X := hX
  letI : SimplyConnectedSpace Y := hY
  let F := TopCat.of (Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber.Fiber f (f x))
  letI : PathConnectedSpace F := by
    letI : Subsingleton (HomotopyGroup.Pi 1 Y (f x)) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := Y) (x := f x)).injective.subsingleton
    exact Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.HomotopyFiber.pathConnectedSpace_fiber
      f x (fun a => ⟨default, Subsingleton.elim _ _⟩)
  let C := Submission.Obl.hs304_simply_connected_cw_comparison.M1.model F
  let e : ContinuousMap C F :=
    (Submission.Obl.hs304_simply_connected_cw_comparison.M1.evaluation F).hom
  let hM := Submission.Obl.hs304_simply_connected_cw_comparison.M1.model_cellularModel F
  letI := Submission.Obl.hs304_simply_connected_cw_comparison.M1.modelCWComplex F
  letI := Submission.Obl.hs304_simply_connected_cw_comparison.M1.model_t2Space F
  letI := Submission.Obl.hs304_simply_connected_cw_comparison.M1.model_pathConnectedSpace F
  obtain ⟨W, hW, p, hp, hs⟩ :=
    Submission.hs304_cw_universal_cover_exists C inferInstance inferInstance ⟨inferInstance⟩
  letI : SimplyConnectedSpace W := hW
  have hfinite :=
    Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.model_cover_locally_finite F
      (Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.fiber_pi1_comm_at f x)
      htorsion W p hp
  have heval := Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.model_evaluation_loops F
    (Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.fiber_evaluation_loops_at f x)
  obtain ⟨hH, hπ⟩ :=
    Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.comparison_of_evaluation e
      hM.surjective
      (fun r c => Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.cellular_pi_bijective
        hM (r + 1) c)
      (fun q => Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.cellular_rational_homology_bijective
        hM (q + 1)) p hp hs hfinite heval
  exact ⟨W, hW, hH, hπ⟩
