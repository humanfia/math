import Submission.Obl.hs304_local_verdier_theory_exists.BidualDescent
import Submission.Obl.hs304_local_verdier_theory_exists.BidualShiftData
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness
import Mathlib.CategoryTheory.Shift.Localization

/-! Shift compatibility for the actual evaluation transported by a dual comparison. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
    [HasShift C ℤ] [HasShift B ℤ]
    (D : Biduality C) (L : C ⥤ B) (E : Bᵒᵖ ⥤ B)
    (e : D.functor ⋙ L ≅ L.op ⋙ E)
    [D.functor.CommShift ℤ] [L.CommShift ℤ] [E.CommShift ℤ]

theorem comparisonBidualEvaluation_commShift
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ)
    [NatTrans.CommShift e.hom ℤ] :
    letI := rightOpShiftData E
    NatTrans.CommShift (comparisonBidualEvaluation D L E e) ℤ := by
  letI := rightOpShiftData D.functor
  letI := rightOpShiftData E
  letI := hD
  letI : NatTrans.CommShift e.inv ℤ := NatTrans.CommShift.of_iso_inv e ℤ
  have hright := rightOpNatTrans_shiftData e.inv
  rw [rightOpComp_shiftData, rightOpCompOp_shiftData] at hright
  letI : (D.functor ⋙ L).rightOp.CommShift ℤ :=
    compositionCommShift D.functor.rightOp L.op
  letI : (L.op ⋙ E).rightOp.CommShift ℤ := compositionCommShift L E.rightOp
  change NatTrans.CommShift (NatTrans.rightOp e.inv) ℤ at hright
  letI := hright
  have hEq : comparisonBidualEvaluation D L E e =
      (Functor.rightUnitor L).hom ≫ (Functor.leftUnitor L).inv ≫
        whiskerRight D.evaluation L ≫ (Functor.associator D.functor.rightOp D.functor L).hom ≫
        whiskerLeft D.functor.rightOp e.hom ≫
        (Functor.associator D.functor.rightOp L.op E).inv ≫
        whiskerRight (NatTrans.rightOp e.inv) E ≫
        (Functor.associator L E.rightOp E).hom := by
    ext X
    simp [comparisonBidualEvaluation]
  rw [hEq]
  infer_instance

theorem descendedBidualEvaluation_commShift
    (hL : ((Functor.whiskeringLeft C B B).obj L).FullyFaithful)
    (hD : letI := rightOpShiftData D.functor
      NatTrans.CommShift D.evaluation ℤ)
    [NatTrans.CommShift e.hom ℤ] :
    letI := rightOpShiftData E
    NatTrans.CommShift (descendedBidualEvaluation D L E e hL) ℤ := by
  letI := rightOpShiftData E
  letI := hL.faithful
  apply Submission.Obl.hs304_open_core_image_duality.shiftCompatible_of_precomp L
  rw [show whiskerLeft L (descendedBidualEvaluation D L E e hL) =
      comparisonBidualEvaluation D L E e from hL.map_preimage _]
  exact comparisonBidualEvaluation_commShift D L E e hD

omit [E.CommShift ℤ] in
/-- Choose the target dual's shift data from the same specified comparison
when the source inclusion is a localization. -/
abbrev comparisonDualCommShift (W : MorphismProperty C) [L.IsLocalization W] :
    E.CommShift ℤ := by
  letI : Localization.Lifting L.op W.op (D.functor ⋙ L) E := ⟨e.symm⟩
  exact Functor.commShiftOfLocalization L.op W.op ℤ (D.functor ⋙ L) E

omit [E.CommShift ℤ] in
theorem comparisonDualComparison_commShift (W : MorphismProperty C) [L.IsLocalization W] :
    letI := comparisonDualCommShift D L E e W
    NatTrans.CommShift e.hom ℤ := by
  letI : Localization.Lifting L.op W.op (D.functor ⋙ L) E := ⟨e.symm⟩
  letI := comparisonDualCommShift D L E e W
  change NatTrans.CommShift (Localization.Lifting.iso L.op W.op (D.functor ⋙ L) E).inv ℤ
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
