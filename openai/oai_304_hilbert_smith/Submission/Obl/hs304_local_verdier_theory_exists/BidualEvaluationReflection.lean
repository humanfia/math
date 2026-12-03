import Submission.Obl.hs304_local_verdier_theory_exists.BidualShiftData
import Submission.Lib.HS304CategoricalForms.ReflexiveDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C B : Type*} [Category* C] [Category* B]
    [HasShift C ℤ] [HasShift B ℤ]
    (D : Biduality C) (E : Biduality B) (L : C ⥤ B)
    [D.functor.CommShift ℤ] [E.functor.CommShift ℤ] [L.CommShift ℤ] [L.Faithful]
    (e : D.functor ⋙ L ≅ L.op ⋙ E.functor)

/-- A faithful shifted realization detects shift compatibility of the specified
evaluation, provided the given dual comparison preserves that evaluation. -/
theorem bidualEvaluation_commShift_of_comparison
    (hE : letI := rightOpShiftData E.functor
      NatTrans.CommShift E.evaluation ℤ)
    [NatTrans.CommShift e.hom ℤ]
    (hcoh : ∀ X : C,
      L.map (D.evaluation.app X) ≫ (e.app (op (D.obj X))).hom =
        E.evaluation.app (L.obj X) ≫ E.map (e.app (op X)).hom) :
    letI := rightOpShiftData D.functor
    NatTrans.CommShift D.evaluation ℤ := by
  letI := rightOpShiftData D.functor
  letI := rightOpShiftData E.functor
  letI := hE
  letI : NatTrans.CommShift e.inv ℤ := NatTrans.CommShift.of_iso_inv e ℤ
  have hright := rightOpNatTrans_shiftData e.hom
  rw [rightOpCompOp_shiftData, rightOpComp_shiftData] at hright
  letI : (D.functor ⋙ L).rightOp.CommShift ℤ :=
    compositionCommShift D.functor.rightOp L.op
  letI : (L.op ⋙ E.functor).rightOp.CommShift ℤ :=
    compositionCommShift L E.functor.rightOp
  change NatTrans.CommShift (NatTrans.rightOp e.hom) ℤ at hright
  letI := hright
  refine NatTrans.CommShift.of_comp_faithful (G := L) (h := ?_)
  have hEq : whiskerRight D.evaluation L =
      (Functor.leftUnitor L).hom ≫ (Functor.rightUnitor L).inv ≫
        whiskerLeft L E.evaluation ≫ (Functor.associator L E.functor.rightOp E.functor).inv ≫
        whiskerRight (NatTrans.rightOp e.hom) E.functor ≫
        (Functor.associator D.functor.rightOp L.op E.functor).hom ≫
        whiskerLeft D.functor.rightOp e.inv ≫
        (Functor.associator D.functor.rightOp D.functor L).inv := by
    ext X
    dsimp only [whiskerRight_app, whiskerLeft_app, NatTrans.comp_app,
      Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app,
      Functor.associator_hom_app, Functor.associator_inv_app, NatTrans.rightOp_app]
    simp only [Category.id_comp, Category.comp_id]
    apply (cancel_mono (e.app (op (D.obj X))).hom).mp
    simpa [Category.assoc, Biduality.obj, Biduality.map, Functor.rightOp] using hcoh X
  rw [hEq]
  infer_instance

end
end Submission.Obl.hs304_local_verdier_theory_exists
