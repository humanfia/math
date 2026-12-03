import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.HomologyPart

/-!
# The frozen conclusion from a cellular model

A Hausdorff CW complex `W` with a cellular model `f : W → Y` of a simply connected `Y`
satisfies the conclusion of `Submission.hs304_simply_connected_cw_comparison`.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory
open Submission.Lib.HS304HomotopyMaps

theorem conclusion_of_cellularModel {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (W : TopCat.{0}) [Topology.CWComplex (Set.univ : Set W)] [T2Space W] (f : C(W, Y))
    (skel : ℕ → Set W) (hM : CellularModel f skel) :
    ∃ (W : TopCat.{0}) (_ : Topology.CWComplex (Set.univ : Set W)), T2Space W ∧
      SimplyConnectedSpace W ∧
      (∀ k : ℕ, 0 < k → Nonempty (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
        (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj W)) ≃ₗ[ℤ]
        ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))))) ∧
      ∀ (r : ℕ) (y : Y), ∃ w : W,
        Nonempty (HomotopyGroup.Pi (r + 2) W w ≃* HomotopyGroup.Pi (r + 2) Y y) := by
  refine ⟨W, inferInstance, inferInstance, hM.simplyConnectedSpace, fun k _ => ?_, fun r y => ?_⟩
  · exact ⟨LinearEquiv.ofBijective _ (hM.homology_bijective k)⟩
  · obtain ⟨w, hw, rfl⟩ := hM.exists_zeroCell y
    exact ⟨w, ⟨MulEquiv.ofBijective (inducedMapHom (r + 1) w f) (hM.pi_bijective (r + 1) hw)⟩⟩

end Submission.Obl.hs304_simply_connected_cw_comparison
