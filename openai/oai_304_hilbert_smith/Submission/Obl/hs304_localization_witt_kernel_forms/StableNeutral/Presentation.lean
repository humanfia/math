-- Adapted from this LOT tree, obligation o236, session x0852,
-- commit 9940df623106cbc9cc576351fe9d920729322133, file Submission/Obl/hs304_witt_zero_stably_neutral/Presentation.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral.Stable

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Duality C}

/-- Evaluate the free presentation in actual forms modulo neutral stabilization. -/
def stableLift (D : Duality C) : FreeAbelianGroup D.Form →+ StableClass D :=
  FreeAbelianGroup.lift stableClass

/-- All four native relations vanish under neutral stabilization. -/
theorem stableLift_relation {z : FreeAbelianGroup D.Form} (hz : WittRelation D z) :
    stableLift D z = 0 := by
  cases hz with
  | isometry A B f =>
    simp only [stableLift, map_sub, FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (Quotient.sound (Stable.of_isometry f))
  | orthogonal A B E h =>
    obtain ⟨e, he⟩ := h
    have hE : stableClass E = stableClass A + stableClass B :=
      Quotient.sound (Stable.of_isometry (Form.isometryOfIsOrthogonalSum e he))
    simp only [stableLift, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [hE]
    abel
  | opposite A B h =>
    obtain ⟨e, he⟩ := h
    simp only [stableLift, map_add, FreeAbelianGroup.lift_apply_of]
    change stableClass (Form.orthSum A B) = 0
    exact stableClass_neutral (Form.isNeutral_of_isometry
      (Form.Isometry.sum (Form.Isometry.refl A) (Form.isometryNegOfIsOpposite e he))
      (diagonalNeutral A))
  | neutral A h =>
    simpa only [stableLift, FreeAbelianGroup.lift_apply_of] using stableClass_neutral h

/-- Subgroup closure retains the finite stabilization witnesses encoded by
`StableClass`; it does not discard them as a mere Witt-class equation. -/
theorem wittRelations_le_stableLift_ker (D : Duality C) :
    wittRelations D ≤ (stableLift D).ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro z hz
  exact stableLift_relation hz

/-- A zero native Witt class is stably isometric to the actual zero form. -/
theorem stable_of_witt_zero {A : D.Form} (hA : wittClass D A = 0) :
    Stable A (zeroForm D) := by
  have hz : FreeAbelianGroup.of A ∈ wittRelations D :=
    (QuotientAddGroup.eq_zero_iff _).mp hA
  have hs : stableLift D (FreeAbelianGroup.of A) = 0 :=
    wittRelations_le_stableLift_ker D hz
  apply Quotient.exact (s := stableSetoid D)
  change stableClass A = (0 : StableClass D)
  simpa only [stableLift, FreeAbelianGroup.lift_apply_of] using hs

end
end Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral
