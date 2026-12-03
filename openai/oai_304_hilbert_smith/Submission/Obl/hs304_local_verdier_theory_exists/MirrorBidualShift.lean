import Submission.Obl.hs304_local_verdier_theory_exists.MirrorBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBidualShift

/-!
Shift comparisons for the actual normalized mirror evaluation. The integer-unit
character allows both signs of the shift comparison without changing evaluation.
The shift calculations follow the same-tree x0121 CochainShifts and
CochainBidualShifts argument, now reflected about an arbitrary center degree.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite HomologicalComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Preadditive C]
    (D : Biduality C) [D.functor.Additive] (m : ℤ) (ε : ℤˣ)

def mirrorCochainOpShiftIso (n : ℤ) :
    shiftFunctor (CochainComplex C ℤ)ᵒᵖ n ⋙ mirrorCochainFunctor D m ≅
      mirrorCochainFunctor D m ⋙ shiftFunctor (CochainComplex C ℤ) n :=
  NatIso.ofComponents (fun K => (ε ^ n) • HomologicalComplex.Hom.isoOfComponents
    (fun i => D.functor.mapIso ((K.unop.XIsoOfEq
      (by omega : m - (i + n) = (m - i) + -n)).op))
    (by
      intro i j hij
      have hd :
          ((shiftFunctor (CochainComplex C ℤ)ᵒᵖ n).obj K).unop.d (m - j) (m - i) =
            (-n).negOnePow • K.unop.d ((m - j) + -n) ((m - i) + -n) := rfl
      dsimp [mirrorCochainFunctor, mirrorComplex, Biduality.map]
      erw [hd]
      simp only [Biduality.map, Int.negOnePow_neg, Units.smul_def, op_zsmul,
        D.functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Preadditive.comp_neg, Preadditive.neg_comp, zsmul_neg]
      congr 2
      rw [← D.functor.map_comp, ← D.functor.map_comp, ← op_comp, ← op_comp,
        d_comp_XIsoOfEq_hom, XIsoOfEq_hom_comp_d]))
    (by
      intro K L f
      ext i
      change D.functor.map (f.unop.f ((m - i) + -n)).op ≫
          ((ε ^ n) • D.functor.map ((L.unop.XIsoOfEq
            (by omega : m - (i + n) = (m - i) + -n)).hom.op)) =
        ((ε ^ n) • D.functor.map ((K.unop.XIsoOfEq
          (by omega : m - (i + n) = (m - i) + -n)).hom.op)) ≫
          D.functor.map (f.unop.f (m - (i + n))).op
      rw [Linear.comp_units_smul, Linear.units_smul_comp,
        ← D.functor.map_comp, ← D.functor.map_comp, ← op_comp, ← op_comp]
      exact congrArg (fun z => (ε ^ n) • D.functor.map z.op)
        (XIsoOfEq_hom_naturality f.unop
          (by omega : m - (i + n) = (m - i) + -n)).symm)

theorem mirrorCochainOpShiftIso_hom_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    ((mirrorCochainOpShiftIso D m ε n).hom.app K).f i =
      (ε ^ n) • D.functor.map ((K.unop.XIsoOfEq
        (by omega : m - (i + n) = (m - i) + -n)).hom.op) := rfl

abbrev mirrorCochainCommShift : (mirrorCochainFunctor D m).CommShift ℤ where
  commShiftIso := mirrorCochainOpShiftIso D m ε
  commShiftIso_zero := by
    ext K i
    rw [Functor.CommShift.isoZero_hom_app]
    change ((mirrorCochainOpShiftIso D m ε 0).hom.app K).f i =
      D.functor.map (((shiftFunctorZero (CochainComplex C ℤ)ᵒᵖ ℤ).hom.app K).unop.f (m - i)).op ≫
        ((shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app
          ((mirrorCochainFunctor D m).obj K)).f i
    simp [mirrorCochainOpShiftIso_hom_f, shiftFunctorZero_op_hom_app,
      shiftFunctorOpIso, CochainComplex.shiftFunctorZero_inv_app_f,
      HomologicalComplex.XIsoOfEq, eqToHom_map, eqToHom_trans]
  commShiftIso_add := by
    intro a b
    ext K i
    rw [Functor.CommShift.isoAdd_hom_app]
    have hAdd := shiftFunctorAdd'_op_hom_app (C := CochainComplex C ℤ) K
      a b (a + b) rfl (-a) (-b) (-(a + b)) (by omega) (by omega) (by omega)
    rw [shiftFunctorAdd'_eq_shiftFunctorAdd] at hAdd
    change ((mirrorCochainOpShiftIso D m ε (a + b)).hom.app K).f i =
      D.functor.map (((shiftFunctorAdd (CochainComplex C ℤ)ᵒᵖ a b).hom.app K).unop.f (m - i)).op ≫
        ((mirrorCochainOpShiftIso D m ε b).hom.app
          ((shiftFunctor (CochainComplex C ℤ)ᵒᵖ a).obj K)).f i ≫
          ((mirrorCochainOpShiftIso D m ε a).hom.app K).f (i + b) ≫
            ((shiftFunctorAdd (CochainComplex C ℤ) a b).inv.app
              ((mirrorCochainFunctor D m).obj K)).f i
    rw [hAdd]
    simp [mirrorCochainOpShiftIso_hom_f, shiftFunctorOpIso,
      CochainComplex.shiftFunctorAdd'_inv_app_f', CochainComplex.shiftFunctorAdd_inv_app_f,
      HomologicalComplex.XIsoOfEq, Linear.comp_units_smul, Linear.units_smul_comp,
      zpow_add, smul_smul, eqToHom_map, eqToHom_trans]
    change eqToHom _ = eqToHom _ ≫
      D.functor.map (𝟙 (op (K.unop.X (((m - i) + -b) + -a)))) ≫
      D.functor.map (𝟙 (op (K.unop.X (((m - i) + -b) + -a)))) ≫ eqToHom _
    simp only [D.functor.map_id, Category.id_comp, eqToHom_trans]

theorem mirrorCochainCommShift_hom_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    letI := mirrorCochainCommShift D m ε
    (((mirrorCochainFunctor D m).commShiftIso n).hom.app K).f i =
      (ε ^ n) • D.functor.map ((K.unop.XIsoOfEq
        (by omega : m - (i + n) = (m - i) + -n)).hom.op) := rfl

theorem mirrorCochainCommShift_inv_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (i : ℤ) :
    letI := mirrorCochainCommShift D m ε
    (((mirrorCochainFunctor D m).commShiftIso n).inv.app K).f i =
      ((ε ^ n)⁻¹) • D.functor.map ((K.unop.XIsoOfEq
        (by omega : m - (i + n) = (m - i) + -n)).inv.op) := rfl

theorem mirrorCochain_map_f {K L : (CochainComplex C ℤ)ᵒᵖ} (f : K ⟶ L) (i : ℤ) :
    ((mirrorCochainFunctor D m).map f).f i = D.functor.map (f.unop.f (m - i)).op := rfl

theorem mirrorBidualEvaluation_app_f (K : CochainComplex C ℤ) (i : ℤ) :
    ((mirrorBidualEvaluation D m).app K).f i =
      (K.XIsoOfEq (by omega : i = m - (m - i))).hom ≫
        D.evaluation.app (K.X (m - (m - i))) := rfl

theorem mirrorCochainRightOpCommShift_hom_f (n : ℤ) (K : CochainComplex C ℤ) (i : ℤ) :
    letI := mirrorCochainCommShift D m ε
    letI := rightOpShiftData (mirrorCochainFunctor D m)
    ((((mirrorCochainFunctor D m).rightOp.commShiftIso n).hom.app K).unop.f i) =
      (ε ^ n) • D.functor.map ((K.XIsoOfEq
        (by omega : (m - i) + n = m - (i + -n))).hom.op) := by
  let := mirrorCochainCommShift D m ε
  letI := rightOpShiftData (mirrorCochainFunctor D m)
  change (((((opOp (CochainComplex C ℤ)) ⋙ (mirrorCochainFunctor D m).op).commShiftIso n).hom.app K).unop.f i) = _
  rw [Functor.commShiftIso_comp_hom_app]
  rw [Functor.op_commShiftIso_hom_app (mirrorCochainFunctor D m) _ n (-n) (by omega),
    commShiftIso_opOp_hom_app K n (-n) (by omega)]
  simp [shiftFunctorOpIso, mirrorCochain_map_f, mirrorCochainCommShift_inv_f,
    HomologicalComplex.XIsoOfEq, eqToHom_map, eqToHom_trans]
  change 𝟙 (D.functor.obj (op (K.X (m - (i + -n))))) ≫ eqToHom _ ≫
    D.functor.map (𝟙 (op (K.X ((m - i) + - -n)))) ≫
    D.functor.map (𝟙 (op (K.X ((m - i) + - -n)))) ≫ eqToHom _ = eqToHom _
  simp only [D.functor.map_id, Category.id_comp, eqToHom_trans]

theorem mirrorCochain_XIsoOfEq_hom (K : CochainComplex C ℤ) {i j : ℤ} (h : i = j) :
    (((mirrorCochainFunctor D m).obj (op K)).XIsoOfEq h).hom =
      D.functor.map ((K.XIsoOfEq (congrArg (fun n => m - n) h)).inv.op) := by
  subst h
  simp only [XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, op_id, D.functor.map_id]
  rfl

theorem mirrorBidualEvaluation_commShift :
    letI := mirrorCochainCommShift D m ε
    letI := rightOpShiftData (mirrorCochainFunctor D m)
    NatTrans.CommShift (mirrorBidualEvaluation D m) ℤ := by
  let := mirrorCochainCommShift D m ε
  letI := rightOpShiftData (mirrorCochainFunctor D m)
  constructor
  intro n
  ext K i
  simp [Functor.commShiftIso_comp_hom_app, mirrorCochainRightOpCommShift_hom_f,
    mirrorCochainCommShift_hom_f, mirrorBidualEvaluation_app_f,
    mirrorCochain_map_f, mirrorCochain_XIsoOfEq_hom]
  simp only [Units.smul_def, op_zsmul, D.functor.map_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_smul]
  simp only [← D.functor.map_comp, ← op_comp]
  rw [XIsoOfEq_hom_comp_XIsoOfEq_inv]
  have hn := D.evaluation.naturality
    (K.XIsoOfEq (by omega : (m - (m - i)) + n = m - (m - (i + n)))).hom
  change (K.XIsoOfEq (by omega : (m - (m - i)) + n = m - (m - (i + n)))).hom ≫
      D.evaluation.app (K.X (m - (m - (i + n)))) =
    D.evaluation.app (K.X ((m - (m - i)) + n)) ≫
      D.functor.map (D.functor.map
        (K.XIsoOfEq (by omega : (m - (m - i)) + n = m - (m - (i + n)))).hom.op).op at hn
  rw [← hn, ← Category.assoc, CochainComplex.XIsoOfEq_shift,
    XIsoOfEq_hom_comp_XIsoOfEq_hom]

section Homotopy
variable [HasBinaryBiproducts C]

/-- Shift data on the actual odd normalized homotopy operation, induced by
its specified mirror comparison. -/
abbrev mirrorHomotopyCommShift (hm : Odd m) : (mirrorHomotopyFunctor D m).CommShift ℤ := by
  letI : (mirrorBiduality D m).functor.CommShift ℤ := mirrorCochainCommShift D m ε
  letI := homotopyQuotient_isLocalization (C := C)
  exact comparisonDualCommShift (mirrorBiduality D m)
    (HomotopyCategory.quotient C (.up ℤ)) (mirrorHomotopyFunctor D m)
    (mirrorHomotopyComparison D m hm) (HomologicalComplex.homotopyEquivalences C (.up ℤ))

theorem mirrorHomotopyBiduality_evaluation_commShift (hm : Odd m) :
    letI : (mirrorHomotopyBiduality D m hm).functor.CommShift ℤ :=
      mirrorHomotopyCommShift D m ε hm
    letI := rightOpShiftData (mirrorHomotopyBiduality D m hm).functor
    NatTrans.CommShift (mirrorHomotopyBiduality D m hm).evaluation ℤ := by
  letI : (mirrorBiduality D m).functor.CommShift ℤ := mirrorCochainCommShift D m ε
  letI := homotopyQuotient_isLocalization (C := C)
  letI : (mirrorHomotopyFunctor D m).CommShift ℤ := mirrorHomotopyCommShift D m ε hm
  letI := rightOpShiftData (mirrorHomotopyFunctor D m)
  letI := comparisonDualComparison_commShift (mirrorBiduality D m)
    (HomotopyCategory.quotient C (.up ℤ)) (mirrorHomotopyFunctor D m)
    (mirrorHomotopyComparison D m hm) (HomologicalComplex.homotopyEquivalences C (.up ℤ))
  exact descendedBidualEvaluation_commShift (mirrorBiduality D m)
    (HomotopyCategory.quotient C (.up ℤ)) (mirrorHomotopyFunctor D m)
    (mirrorHomotopyComparison D m hm) (Functor.FullyFaithful.ofFullyFaithful _)
    (mirrorBidualEvaluation_commShift D m ε)

/-- The dimension `2j+3` normalization retains the same shift-compatible evaluation. -/
theorem oddNormalizedHomotopyBiduality_evaluation_commShift (j : ℕ) :
    letI : (oddNormalizedHomotopyBiduality D j).functor.CommShift ℤ :=
      mirrorHomotopyCommShift D (2 * j + 3 : ℤ) ε ⟨(j : ℤ) + 1, by omega⟩
    letI := rightOpShiftData (oddNormalizedHomotopyBiduality D j).functor
    NatTrans.CommShift (oddNormalizedHomotopyBiduality D j).evaluation ℤ :=
  mirrorHomotopyBiduality_evaluation_commShift D (2 * j + 3 : ℤ) ε _

end Homotopy

end
end Submission.Obl.hs304_local_verdier_theory_exists
