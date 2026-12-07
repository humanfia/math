import Submission.Lib.HS304SignatureAlgebra.WittTranslate

/-! The accepted signed shift API, together with compatibility of a functor's
specified shift comparison with these exact data. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite

export Submission.Lib.HS304SignatureAlgebra
  (signedShiftComm signedShiftComm_hom_app shiftFunctorComm_zero_left_hom_app
    shiftFunctorComm_add_left_hom_app signedShiftCommShift triangleSignIso
    signedShift_isTriangulated)

section Components
variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive]

theorem signedShiftCommShift_hom_app (n a : ℤ) (X : C) :
    letI := signedShiftCommShift (C := C) n
    ((shiftFunctor C n).commShiftIso a).hom.app X =
      (a * n).negOnePow • (shiftFunctorComm C a n).hom.app X := rfl
end Components

section FunctorShift
variable {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [HasShift A ℤ] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
    (F : A ⥤ B) [F.Additive] [F.CommShift ℤ]

/-- The specified shift comparison itself commutes with shifts, when the two
shift functors carry the signed data used by exact functors. -/
theorem commShiftIso_signed_commShift (m : ℤ) :
    letI := signedShiftCommShift (C := A) m
    letI := signedShiftCommShift (C := B) m
    NatTrans.CommShift (F.commShiftIso m).hom ℤ := by
  letI := signedShiftCommShift (C := A) m
  letI := signedShiftCommShift (C := B) m
  constructor
  intro n
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.commShiftIso_comp_hom_app, signedShiftCommShift_hom_app,
    Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [Functor.map_shiftFunctorComm]
  simp

end FunctorShift
end Submission.Obl.hs304_local_verdier_theory_exists
