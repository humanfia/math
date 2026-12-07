import Submission.Obl.hs304_local_verdier_theory_exists.ComplexBiduality
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp

/-!
# Shift compatibility of the actual cochain evaluation

The natural evaluation need not be invertible. We use the unscaled comparison
for the unsigned opposite-degree differential and Mathlib's reversed shift
on the opposite category.

The shift calculations are adapted from the same LOT tree, o028, session
x0121: Submission/Lib/HS304SignatureAlgebra/CochainShifts.lean and
CochainBidualShifts.lean. The natural evaluation is the one in x0748's
ComplexBiduality.lean; no replacement evaluation is chosen.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite HomologicalComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
universe v u
noncomputable section
variable {C : Type u} [Category.{v} C] [Preadditive C]
  (D : Submission.Lib.HS304CategoricalForms.Biduality C) [D.functor.Additive]

-- Adapted from the same LOT tree, o028, x0121,
-- HS304SignatureAlgebra/{CochainShifts,CochainBidualShifts}.lean.
-- The evaluation below need not be invertible.
def cochainDualOpShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex C ℤ)ᵒᵖ n ⋙ cochainDual D ≅
      cochainDual D ⋙ shiftFunctor (CochainComplex C ℤ) n :=
  NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents
    (fun i => D.functor.mapIso ((K.unop.XIsoOfEq
      (by omega : -(i + n) = -i + -n)).op))
    (by
      intro i j hij
      change D.functor.map ((K.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).hom.op) ≫
          (n.negOnePow • D.functor.map (K.unop.d (-(j + n)) (-(i + n))).op) =
        D.functor.map (((-n).negOnePow • K.unop.d (-j + -n) (-i + -n)).op) ≫
          D.functor.map ((K.unop.XIsoOfEq (by omega : -(j + n) = -j + -n)).hom.op)
      simp only [Int.negOnePow_neg, Units.smul_def, op_zsmul, D.functor.map_zsmul,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      rw [← D.functor.map_comp, ← D.functor.map_comp, ← op_comp, ← op_comp,
        d_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_d]))
    (by
      intro K L f
      ext i
      change D.functor.map (f.unop.f (-i + -n)).op ≫
          D.functor.map ((L.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).hom.op) =
        D.functor.map ((K.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).hom.op) ≫
          D.functor.map (f.unop.f (-(i + n))).op
      rw [← D.functor.map_comp, ← D.functor.map_comp, ← op_comp, ← op_comp]
      exact congrArg (fun z => D.functor.map z.op)
        (HomologicalComplex.XIsoOfEq_hom_naturality f.unop
          (by omega : -(i + n) = -i + -n)).symm)

theorem cochainDualOpShiftIso_hom_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    ((cochainDualOpShiftIso D n).hom.app K).f i =
      D.functor.map ((K.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).hom.op) := rfl

abbrev cochainDualCommShift : (cochainDual D).CommShift ℤ where
  commShiftIso := cochainDualOpShiftIso D
  commShiftIso_zero := by
    ext K i
    rw [Functor.CommShift.isoZero_hom_app]
    change ((cochainDualOpShiftIso D 0).hom.app K).f i =
      D.functor.map (((shiftFunctorZero (CochainComplex C ℤ)ᵒᵖ ℤ).hom.app K).unop.f (-i)).op ≫
        ((shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app ((cochainDual D).obj K)).f i
    simp [cochainDualOpShiftIso_hom_f, shiftFunctorZero_op_hom_app,
      shiftFunctorOpIso, CochainComplex.shiftFunctorZero_inv_app_f,
      HomologicalComplex.XIsoOfEq, eqToHom_map, eqToHom_trans]
  commShiftIso_add := by
    intro a b
    ext K i
    rw [Functor.CommShift.isoAdd_hom_app]
    have hAdd := shiftFunctorAdd'_op_hom_app (C := CochainComplex C ℤ) K
      a b (a + b) rfl (-a) (-b) (-(a + b)) (by omega) (by omega) (by omega)
    rw [shiftFunctorAdd'_eq_shiftFunctorAdd] at hAdd
    change ((cochainDualOpShiftIso D (a + b)).hom.app K).f i =
      D.functor.map (((shiftFunctorAdd (CochainComplex C ℤ)ᵒᵖ a b).hom.app K).unop.f (-i)).op ≫
        ((cochainDualOpShiftIso D b).hom.app ((shiftFunctor (CochainComplex C ℤ)ᵒᵖ a).obj K)).f i ≫
          ((cochainDualOpShiftIso D a).hom.app K).f (i + b) ≫
            ((shiftFunctorAdd (CochainComplex C ℤ) a b).inv.app ((cochainDual D).obj K)).f i
    rw [hAdd]
    simp [cochainDualOpShiftIso_hom_f, shiftFunctorOpIso,
      CochainComplex.shiftFunctorAdd'_inv_app_f', CochainComplex.shiftFunctorAdd_inv_app_f,
      HomologicalComplex.XIsoOfEq, eqToHom_map, eqToHom_trans]
    change eqToHom _ = eqToHom _ ≫
      D.functor.map (𝟙 (op (K.unop.X ((-i + -b) + -a)))) ≫
      D.functor.map (𝟙 (op (K.unop.X ((-i + -b) + -a)))) ≫ eqToHom _
    simp only [D.functor.map_id, Category.id_comp, eqToHom_trans]

abbrev cochainDualRightOpCommShift : (cochainDual D).rightOp.CommShift ℤ := by
  letI := cochainDualCommShift D
  change (opOp (CochainComplex C ℤ) ⋙ (cochainDual D).op).CommShift ℤ
  infer_instance

theorem cochainDualCommShift_hom_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    letI := cochainDualCommShift D
    (((cochainDual D).commShiftIso n).hom.app K).f i =
      D.functor.map ((K.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).hom.op) := rfl

theorem cochainDualCommShift_inv_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    letI := cochainDualCommShift D
    (((cochainDual D).commShiftIso n).inv.app K).f i =
      D.functor.map ((K.unop.XIsoOfEq (by omega : -(i + n) = -i + -n)).inv.op) := rfl

theorem cochainDual_map_f {K L : (CochainComplex C ℤ)ᵒᵖ} (f : K ⟶ L) (i : ℤ) :
    ((cochainDual D).map f).f i = D.functor.map (f.unop.f (-i)).op := rfl

theorem cochainEvaluation_app_f (K : CochainComplex C ℤ) (i : ℤ) :
    ((cochainEvaluation D).app K).f i =
      (K.XIsoOfEq (by omega : i = - -i)).hom ≫ D.evaluation.app (K.X (- -i)) := rfl

theorem cochainDualRightOpCommShift_hom_f (n : ℤ) (K : CochainComplex C ℤ) (i : ℤ) :
    letI := cochainDualCommShift D
    letI := cochainDualRightOpCommShift D
    ((((cochainDual D).rightOp.commShiftIso n).hom.app K).unop.f i) =
      D.functor.map ((K.XIsoOfEq (by omega : -i + n = -(i + -n))).hom.op) := by
  let := cochainDualCommShift D
  let := cochainDualRightOpCommShift D
  change (((((opOp (CochainComplex C ℤ)) ⋙ (cochainDual D).op).commShiftIso n).hom.app K).unop.f i) = _
  rw [Functor.commShiftIso_comp_hom_app]
  rw [Functor.op_commShiftIso_hom_app (cochainDual D) _ n (-n) (by omega),
    commShiftIso_opOp_hom_app K n (-n) (by omega)]
  simp [shiftFunctorOpIso, cochainDual_map_f, cochainDualCommShift_inv_f,
    HomologicalComplex.XIsoOfEq, eqToHom_map]
  change 𝟙 (D.functor.obj (op (K.X (-(i + -n))))) ≫ eqToHom _ ≫
    D.functor.map (𝟙 (op (K.X (-i + - -n)))) ≫
    D.functor.map (𝟙 (op (K.X (-i + - -n)))) ≫ eqToHom _ = eqToHom _
  simp only [D.functor.map_id, Category.id_comp, eqToHom_trans]

theorem cochainDual_XIsoOfEq_hom (K : CochainComplex C ℤ) {i j : ℤ} (h : i = j) :
    (((cochainDual D).obj (op K)).XIsoOfEq h).hom =
      D.functor.map ((K.XIsoOfEq (congrArg Neg.neg h)).inv.op) := by
  subst h
  simp only [XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, op_id, D.functor.map_id]
  rfl

theorem cochainEvaluation_commShift :
    letI := cochainDualCommShift D
    letI := cochainDualRightOpCommShift D
    NatTrans.CommShift (cochainEvaluation D) ℤ := by
  let := cochainDualCommShift D
  let := cochainDualRightOpCommShift D
  constructor
  intro n
  ext K i
  simp [Functor.commShiftIso_comp_hom_app, cochainDualRightOpCommShift_hom_f,
    cochainDualCommShift_hom_f, cochainEvaluation_app_f,
    cochainDual_map_f, cochainDual_XIsoOfEq_hom]
  simp only [← D.functor.map_comp, ← op_comp]
  rw [XIsoOfEq_hom_comp_XIsoOfEq_inv]
  have hn := D.evaluation.naturality
    (K.XIsoOfEq (by omega : - -i + n = - -(i + n))).hom
  change (K.XIsoOfEq (by omega : - -i + n = - -(i + n))).hom ≫
      D.evaluation.app (K.X (- -(i + n))) =
    D.evaluation.app (K.X (- -i + n)) ≫
      D.functor.map (D.functor.map
        (K.XIsoOfEq (by omega : - -i + n = - -(i + n))).hom.op).op at hn
  rw [← hn, ← Category.assoc, CochainComplex.XIsoOfEq_shift,
    XIsoOfEq_hom_comp_XIsoOfEq_hom]

end
end Submission.Obl.hs304_local_verdier_theory_exists
