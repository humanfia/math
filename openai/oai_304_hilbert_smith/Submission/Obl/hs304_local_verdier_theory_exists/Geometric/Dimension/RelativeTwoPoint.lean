-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/RelativeTwoPoint.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.TwoPointCover
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.RelativeConstant

/-! The actual relative top line for a preconnected space with a two-point boundary. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_verdier_core_stability
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

/-- The relative connecting map has kernel the constant boundary values. -/
theorem relativeTwoPoint_connecting_zero_iff {Z : Set X} (hZ : IsClosed Z)
    (hX : _root_.IsPreconnected (Set.univ : Set X))
    (p q : Z) (hcover : ∀ z : Z, z = p ∨ z = q) (c : (H 0 X).obj (L Z)) :
    Hδ (vanishingShortComplex_shortExact hZ) 0 1 (by norm_num) c = 0 ↔
      twoPointDifference p q c = 0 := by
  constructor
  · intro hc
    obtain ⟨y, rfl⟩ := H_exact₃ (vanishingShortComplex_shortExact hZ) 0 1 (by norm_num) c hc
    change twoPointDifference p q ((H 0 X).map (closedRestriction hZ) y) = 0
    rw [← ambientToUnivIso_comp_closedRestriction hZ, Functor.map_comp]
    exact twoPointDifference_res_zero (Set.subset_univ Z) hX p q
      ((H 0 X).map (ambientToUnivIso X).hom y)
  · intro hc
    obtain ⟨y₀, hy₀⟩ := exists_H0_res_of_twoPointDifference_zero (Set.subset_univ Z) p q hcover c hc
    obtain ⟨y, hy⟩ :=
      (ConcreteCategory.bijective_of_isIso ((H 0 X).map (ambientToUnivIso X).hom)).surjective y₀
    have he : (H 0 X).map (closedRestriction hZ) y = c := by
      rw [← ambientToUnivIso_comp_closedRestriction hZ, Functor.map_comp]
      change (H 0 X).map (res (Set.subset_univ Z))
        ((H 0 X).map (ambientToUnivIso X).hom y) = c
      rw [hy]
      exact hy₀
    rw [← he]
    exact H_comp_δ (vanishingShortComplex_shortExact hZ) 0 1 (by norm_num) y

/-- The first relative cohomology of an H1-acyclic preconnected compact
space with a two-point closed boundary is the actual value-difference line. -/
def relativeTwoPointH1Iso {Z : Set X} (hZ : IsClosed Z)
    (hX : _root_.IsPreconnected (Set.univ : Set X))
    (p q : Z) (hpq : p ≠ q) (hcover : ∀ z : Z, z = p ∨ z = q)
    (hzX : IsZero ((H 1 X).obj (locallyConstantModuleSheaf ℝ X))) :
    (H 1 X).obj (vanishingSheaf Z) ≅ ModuleCat.of ℝ ℝ := by
  let δ := (Hδ (vanishingShortComplex_shortExact hZ) 0 1 (by norm_num)).hom
  let d := twoPointDifference p q
  have hδ : Function.Surjective δ := by
    intro v
    exact H_exact₁ (vanishingShortComplex_shortExact hZ) 0 1 (by norm_num) v
      ((ModuleCat.isZero_iff_subsingleton.mp hzX).elim _ _)
  have hd : Function.Surjective d := twoPointDifference_surjective p q hpq hcover
  have hker : LinearMap.ker δ = LinearMap.ker d := by
    ext c
    exact relativeTwoPoint_connecting_zero_iff hZ hX p q hcover c
  exact ((δ.quotKerEquivOfSurjective hδ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (d.quotKerEquivOfSurjective hd))).toModuleIso

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
