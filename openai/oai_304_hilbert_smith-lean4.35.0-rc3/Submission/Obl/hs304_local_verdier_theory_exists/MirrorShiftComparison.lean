import Submission.Obl.hs304_local_verdier_theory_exists.MirrorBidualShift
import Submission.Obl.hs304_local_verdier_theory_exists.SignedShift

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
    (D : Biduality C) [D.functor.Additive] (m : ℤ)

/-- The actual odd mirror comparison uses the signed shift data required for
triangle exactness of the target shift. -/
theorem mirrorCochainShiftComparison_commShift (hm : Odd m) :
    letI := cochainDualCommShift D
    letI := signedShiftCommShift (C := CochainComplex C ℤ) (-m)
    letI := mirrorCochainCommShift D m (-1)
    NatTrans.CommShift (mirrorCochainShiftComparison D m hm).hom ℤ := by
  letI := cochainDualCommShift D
  letI := signedShiftCommShift (C := CochainComplex C ℤ) (-m)
  letI := mirrorCochainCommShift D m (-1)
  constructor
  intro n
  ext K i
  obtain ⟨K⟩ := K
  simp only [NatTrans.comp_app, HomologicalComplex.comp_f, whiskerRight_app,
    whiskerLeft_app, Functor.commShiftIso_comp_hom_app,
    CochainComplex.shiftFunctor_map_f']
  change ((-1 : ℤˣ) ^ n • D.functor.map ((K.XIsoOfEq
      (by omega : m - (i + n) = (m - i) + -n)).hom.op)) ≫
      D.functor.map ((K.XIsoOfEq
        (by omega : -((i + n) + -m) = m - (i + n))).hom.op) =
    D.functor.map (((K⟦-n⟧).XIsoOfEq
      (by omega : -(i + -m) = m - i)).hom.op) ≫
      D.functor.map ((K.XIsoOfEq
        (by omega : -((i + -m) + n) = -(i + -m) + -n)).hom.op) ≫
      ((n * -m).negOnePow •
        (((shiftFunctorComm (CochainComplex C ℤ) n (-m)).hom.app
          ((cochainDual D).obj (op K))).f i))
  rw [CochainComplex.shiftFunctorComm_hom_app_f, cochainDual_XIsoOfEq_hom,
    CochainComplex.XIsoOfEq_shift]
  simp only [mul_neg, Int.negOnePow_neg]
  have hphase : (n * m).negOnePow = (-1 : ℤˣ) ^ n := by
    rw [Int.negOnePow, mul_comm n m, zpow_mul, ← Int.negOnePow, Int.negOnePow_odd m hm]
  rw [hphase]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul]
  congr 1
  simp [HomologicalComplex.XIsoOfEq, ← eqToHom_map, eqToHom_trans]

end
end Submission.Obl.hs304_local_verdier_theory_exists
