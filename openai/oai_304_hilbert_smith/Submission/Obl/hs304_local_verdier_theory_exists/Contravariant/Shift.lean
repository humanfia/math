-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/Shift.lean.
-- Original source credits are retained below.
-- Continued from session x0625, o168, commit 9e1aa16 (native contravariant derived functors).
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.Contravariant.Transpose
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

/-!
# The contravariant complex functor commutes with shifts

For the shift on `(CochainComplex C ℤ)ᵒᵖ` in which the shift by `n` is the
opposite of the shift by `-n`, the functor `complexFunctor F` commutes with
shifts; the comparison isomorphisms are the identity in every degree, up to
the canonical identifications `K^{-p-n} = K^{-(p+n)}`.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Category Limits Opposite CochainComplex HomComplex
open CategoryTheory.Pretriangulated.Opposite

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : Cᵒᵖ ⥤ D) [F.Additive]

/-- The image of a shifted complex is the opposite shift of the image. -/
def shiftCompIso (K : CochainComplex C ℤ) (n m : ℤ) (hnm : n + m = 0) :
    obj F (K⟦m⟧) ≅ (obj F K)⟦n⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => F.mapIso (K.XIsoOfEq (show -(p + n) = -p + m by omega)).op) (by
      intro p q hpq
      dsimp
      obtain rfl : m = -n := by omega
      rw [Int.negOnePow_neg]
      simp only [Iso.op_hom, Units.smul_def, op_zsmul, F.map_zsmul, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, ← F.map_comp, ← op_comp, HomologicalComplex.XIsoOfEq_hom_comp_d,
        HomologicalComplex.d_comp_XIsoOfEq_hom])

@[simp]
lemma shiftCompIso_hom_f (K : CochainComplex C ℤ) (n m : ℤ) (hnm : n + m = 0) (p : ℤ) :
    (shiftCompIso F K n m hnm).hom.f p =
      F.map ((K.XIsoOfEq (show -(p + n) = -p + m by omega)).hom).op := rfl

@[simp]
lemma shiftCompIso_inv_f (K : CochainComplex C ℤ) (n m : ℤ) (hnm : n + m = 0) (p : ℤ) :
    (shiftCompIso F K n m hnm).inv.f p =
      F.map ((K.XIsoOfEq (show -(p + n) = -p + m by omega)).inv).op := rfl

@[reassoc]
lemma shiftCompIso_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n m : ℤ)
    (hnm : n + m = 0) :
    map F (φ⟦m⟧') ≫ (shiftCompIso F K n m hnm).hom =
      (shiftCompIso F L n m hnm).hom ≫ (map F φ)⟦n⟧' := by
  ext p
  simp only [HomologicalComplex.comp_f, shiftCompIso_hom_f, CochainComplex.shiftFunctor_map_f',
    ← F.map_comp, ← op_comp]
  congr 2
  exact (HomologicalComplex.XIsoOfEq_hom_naturality φ _).symm

/-- The shift comparison as a natural isomorphism. -/
def shiftNatIso (n : ℤ) :
    CategoryTheory.shiftFunctor (CochainComplex C ℤ)ᵒᵖ n ⋙ complexFunctor F ≅
      complexFunctor F ⋙ CategoryTheory.shiftFunctor (CochainComplex D ℤ) n :=
  Functor.isoWhiskerRight
      (Pretriangulated.shiftFunctorOpIso (CochainComplex C ℤ) n (-n) (add_neg_cancel n))
      (complexFunctor F) ≪≫
    NatIso.ofComponents (fun K => shiftCompIso F K.unop n (-n) (add_neg_cancel n)) (by
      intro K L φ
      exact shiftCompIso_naturality F φ.unop n (-n) (add_neg_cancel n))

lemma shiftNatIso_hom_app_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (p : ℤ) :
    ((shiftNatIso F n).hom.app K).f p =
      ((complexFunctor F).map ((Pretriangulated.shiftFunctorOpIso (CochainComplex C ℤ) n (-n)
        (add_neg_cancel n)).hom.app K)).f p ≫
        F.map ((K.unop.XIsoOfEq (show -(p + n) = -p + -n by omega)).hom).op := rfl

lemma shiftNatIso_inv_app_f (n : ℤ) (K : (CochainComplex C ℤ)ᵒᵖ) (p : ℤ) :
    ((shiftNatIso F n).inv.app K).f p =
      F.map ((K.unop.XIsoOfEq (show -(p + n) = -p + -n by omega)).inv).op ≫
      ((complexFunctor F).map ((Pretriangulated.shiftFunctorOpIso (CochainComplex C ℤ) n (-n)
        (add_neg_cancel n)).inv.app K)).f p := rfl

scoped instance commShift : (complexFunctor F).CommShift ℤ where
  commShiftIso n := shiftNatIso F n
  commShiftIso_zero := by
    ext K p
    rw [shiftNatIso_hom_app_f]
    simp [Functor.CommShift.isoZero_hom_app, Pretriangulated.shiftFunctorZero_op_hom_app,
      Pretriangulated.shiftFunctorOpIso, eqToHom_map, HomologicalComplex.eqToHom_f,
      CochainComplex.shiftFunctorZero_inv_app_f, HomologicalComplex.XIsoOfEq, complexFunctor]
  commShiftIso_add a b := by
    ext K p
    rw [shiftNatIso_hom_app_f, Functor.CommShift.isoAdd_hom_app,
      ← shiftFunctorAdd'_eq_shiftFunctorAdd, ← shiftFunctorAdd'_eq_shiftFunctorAdd,
      Pretriangulated.shiftFunctorAdd'_op_hom_app K a b (a + b) rfl (-a) (-b) (-(a + b))
        (by omega) (by omega) (by omega)]
    simp only [HomologicalComplex.comp_f, Functor.map_comp, shiftNatIso_hom_app_f]
    simp [Pretriangulated.shiftFunctorOpIso, eqToHom_map, HomologicalComplex.eqToHom_f,
      CochainComplex.shiftFunctorAdd'_inv_app_f', HomologicalComplex.XIsoOfEq, complexFunctor,
      CochainComplex.shiftFunctor_map_f']
    rw [shiftNatIso_hom_app_f]
    simp [Pretriangulated.shiftFunctorOpIso, eqToHom_map, HomologicalComplex.eqToHom_f,
      HomologicalComplex.XIsoOfEq, complexFunctor]

lemma commShiftIso_eq (n : ℤ) : (complexFunctor F).commShiftIso n = shiftNatIso F n := rfl

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
