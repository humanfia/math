import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Homotopy
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.LeftOpShift
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBidualShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
noncomputable section

section Native
variable {C : Type*} [Category* C] [Preadditive C]
    (F : Cᵒᵖ ⥤ C) [F.Additive]

/-- The native homotopy operation is the actual quotient of its cochain operation. -/
def nativeCochainHomotopyComparison :
    Contravariant.complexFunctor F ⋙ HomotopyCategory.quotient C (.up ℤ) ≅
      (HomotopyCategory.quotient C (.up ℤ)).op ⋙
        (Contravariant.homotopyFunctorCov F).leftOp :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro K L f
    simp [Contravariant.homotopyFunctorCov, Contravariant.complexToHomotopyOp,
      Contravariant.complexFunctorCov, CategoryTheory.Quotient.lift]
    rfl)

/-- Both sides use the native negative opposite shifts, including the canonical
transport across double opposites. -/
theorem nativeCochainHomotopyComparison_commShift :
    NatTrans.CommShift (nativeCochainHomotopyComparison F).hom ℤ := by
  constructor
  intro n
  ext K
  simp only [Functor.commShiftIso_comp_hom_app, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app]
  simp only [nativeCochainHomotopyComparison, NatIso.ofComponents_hom_app,
    CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  dsimp only [Iso.refl_hom, Functor.comp_obj]
  simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  change _ = _ ≫ (((Contravariant.homotopyFunctorCov F).op ⋙
    unopUnop (HomotopyCategory C (.up ℤ))).commShiftIso n).hom.app
      ((HomotopyCategory.quotient C (.up ℤ)).op.obj K)
  rw [Functor.commShiftIso_comp_hom_app]
  simp only [Functor.op_commShiftIso_hom_app _ _ n (-n) (by omega),
    commShiftIso_unopUnop_hom_app _ n (-n) (by omega)]
  letI : (Contravariant.complexFunctor F).CommShift ℤ := Contravariant.commShift F
  letI : (Contravariant.complexFunctorCov F).CommShift ℤ :=
    Contravariant.complexFunctorCov_commShift F
  letI : (Contravariant.complexToHomotopyOp F).CommShift ℤ :=
    Contravariant.complexToHomotopyOp_commShift F
  letI : (Contravariant.homotopyFunctorCov F).CommShift ℤ :=
    Contravariant.homotopyFunctorCov_commShift F
  simp [shiftFunctorOpIso, CategoryTheory.Quotient.LiftCommShift.iso_inv_app,
    Contravariant.homotopyFunctorCov_commShift, CategoryTheory.Quotient.liftCommShift_commShiftIso,
    Contravariant.homotopyFunctorCov]
  repeat' erw [CategoryTheory.Functor.map_id]
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id, unop_id]
  erw [CategoryTheory.Quotient.liftCommShift_commShiftIso]
  erw [CategoryTheory.Quotient.LiftCommShift.iso_inv_app]
  dsimp only [Functor.comp_obj, Functor.op_obj, Functor.leftOp_obj]
  simp only [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
    CategoryTheory.unop_id, CategoryTheory.unop_comp, Quiver.Hom.unop_op]
  repeat' first
    | erw [CategoryTheory.unop_id]
    | erw [CategoryTheory.Category.id_comp]
    | erw [CategoryTheory.Category.comp_id]

  change _ = ((Contravariant.homotopyFunctorCov F).map
      (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (-n)).inv.app K.unop)).unop ≫
    ((((Contravariant.homotopyFunctorCov F).map
      (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (-n)).hom.app K.unop)).unop ≫
    (((Contravariant.complexToHomotopyOp F).commShiftIso (-n)).inv.app K.unop).unop) ≫ _)
  rw [Category.assoc, ← Category.assoc ((Contravariant.homotopyFunctorCov F).map
      (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso (-n)).inv.app K.unop)).unop]
  rw [← CategoryTheory.unop_comp, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, CategoryTheory.unop_id,
    Category.id_comp]
  change _ = (((Contravariant.complexFunctorCov F ⋙
      (HomotopyCategory.quotient C (.up ℤ)).op).commShiftIso (-n)).inv.app K.unop).unop ≫ _
  rw [Functor.commShiftIso_comp_inv_app]
  rw [Functor.op_commShiftIso_inv_app _ _ (-n) n (by omega)]
  change _ = (_ ≫ (HomotopyCategory.quotient C (.up ℤ)).op.map
    ((((opOp (CochainComplex C ℤ)) ⋙ (Contravariant.complexFunctor F).op).commShiftIso (-n)).inv.app K.unop)).unop ≫ _
  rw [Functor.commShiftIso_comp_inv_app]
  rw [Functor.op_commShiftIso_inv_app _ _ (-n) n (by omega),
    commShiftIso_opOp_inv_app _ (-n) n (by omega)]
  simp [CategoryTheory.Functor.map_comp, CategoryTheory.unop_comp, shiftFunctorOpIso,
    eqToHom_map, eqToHom_trans]
  erw [CategoryTheory.unop_id, Contravariant.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  erw [← CategoryTheory.Functor.map_comp_assoc, ← Contravariant.map_comp]
  rw [eqToHom_trans]
  erw [Contravariant.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end Native

section Bidual
variable {C : Type*} [Category* C] [Preadditive C] (D : Biduality C) [D.functor.Additive]

/-- The explicit unscaled cochain comparison equals the native one. -/
theorem cochainDualCommShift_eq_native :
    cochainDualCommShift D = (show (cochainDual D).CommShift ℤ from
      Contravariant.commShift D.functor) := by
  apply commShiftData_ext
  intro n
  ext K i
  rw [cochainDualCommShift_hom_f]
  change _ = ((Contravariant.shiftNatIso D.functor n).hom.app K).f i
  rw [Contravariant.shiftNatIso_hom_app_f]
  simp [shiftFunctorOpIso, Contravariant.complexFunctor_map, Contravariant.map_f]

/-- Native left-opposite shift data on the literal weak homotopy dual. -/
abbrev nativeHomotopyDualCommShift : (bidualHomotopyFunctor D).CommShift ℤ := by
  change (Contravariant.homotopyFunctorCov D.functor).leftOp.CommShift ℤ
  infer_instance

theorem bidualHomotopyComparison_native_commShift :
    letI : (cochainBiduality D).functor.CommShift ℤ := cochainDualCommShift D
    letI := nativeHomotopyDualCommShift D
    NatTrans.CommShift (bidualHomotopyComparison D).hom ℤ := by
  have h := nativeCochainHomotopyComparison_commShift D.functor
  have heq := cochainDualCommShift_eq_native D
  dsimp only at heq
  erw [← heq] at h
  exact h

/-- The actual quotient evaluation commutes with the native homotopy dual's
shifts. No invertibility, zero object or biproduct hypothesis is needed. -/
theorem homotopyBiduality_evaluation_native_commShift :
    letI : (homotopyBiduality D).functor.CommShift ℤ := nativeHomotopyDualCommShift D
    letI := rightOpShiftData (homotopyBiduality D).functor
    NatTrans.CommShift (homotopyBiduality D).evaluation ℤ := by
  letI : (cochainBiduality D).functor.CommShift ℤ := cochainDualCommShift D
  letI : (bidualHomotopyFunctor D).CommShift ℤ := nativeHomotopyDualCommShift D
  letI := rightOpShiftData (bidualHomotopyFunctor D)
  letI := bidualHomotopyComparison_native_commShift D
  exact descendedBidualEvaluation_commShift (cochainBiduality D)
    (HomotopyCategory.quotient C (.up ℤ)) (bidualHomotopyFunctor D)
    (bidualHomotopyComparison D) (Functor.FullyFaithful.ofFullyFaithful _)
    (cochainEvaluation_commShift D)

end Bidual
end
end Submission.Obl.hs304_local_verdier_theory_exists
