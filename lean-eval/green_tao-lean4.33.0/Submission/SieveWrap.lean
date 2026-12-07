import Submission.SieveCanonical

open scoped BigOperators

namespace Submission.SieveWrap

open Finset
open Submission.LinearForms

def affineRepresentativeValue {arity modulus : ℕ} (form : AffineForm arity)
    (point : Fin arity → ZMod modulus) : ℤ :=
  form.evalInt (fun index => (point index).val)

def affineWrapQuotient {arity : ℕ} (modulus : ℕ) (form : AffineForm arity)
    (point : Fin arity → ZMod modulus) : ℤ :=
  affineRepresentativeValue form point / (modulus : ℤ)

def affineWrapBound (arity coefficientBound : ℕ) : ℕ :=
  coefficientBound * (arity + 1) + 2

lemma affineRepresentativeValue_eq_evalMod_val_add_wrap
    {arity modulus : ℕ} (hModulus : 0 < modulus)
    (form : AffineForm arity) (point : Fin arity → ZMod modulus) :
    affineRepresentativeValue form point =
      ((form.evalMod point).val : ℤ) +
        modulus * affineWrapQuotient modulus form point := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  have hCast :
      (affineRepresentativeValue form point : ZMod modulus) =
        form.evalMod point := by
    unfold affineRepresentativeValue AffineForm.evalInt AffineForm.evalMod
    push_cast
    simp only [ZMod.natCast_zmod_val]
  calc
    affineRepresentativeValue form point =
        affineRepresentativeValue form point % (modulus : ℤ) +
          modulus * (affineRepresentativeValue form point / (modulus : ℤ)) :=
      (Int.emod_add_mul_ediv _ _).symm
    _ = ((form.evalMod point).val : ℤ) +
        modulus * affineWrapQuotient modulus form point := by
      rw [← ZMod.val_intCast (affineRepresentativeValue form point), hCast]
      rfl

lemma wTricked_evalMod_eq_shiftedRepresentative
    {arity modulus : ℕ} (hModulus : 0 < modulus)
    (wModulus residue : ℕ) (form : AffineForm arity)
    (point : Fin arity → ZMod modulus) :
    (wModulus * (form.evalMod point).val + residue : ℕ) =
      wModulus * affineRepresentativeValue form point + residue -
        wModulus * modulus * affineWrapQuotient modulus form point := by
  push_cast
  rw [affineRepresentativeValue_eq_evalMod_val_add_wrap hModulus]
  ring

lemma dvd_wTricked_evalMod_iff_dvd_shiftedRepresentative
    {arity modulus : ℕ} (hModulus : 0 < modulus)
    (divisor wModulus residue : ℕ) (form : AffineForm arity)
    (point : Fin arity → ZMod modulus) :
    divisor ∣ wModulus * (form.evalMod point).val + residue ↔
      (divisor : ℤ) ∣
        wModulus * affineRepresentativeValue form point + residue -
          wModulus * modulus * affineWrapQuotient modulus form point := by
  rw [← Int.natCast_dvd_natCast]
  rw [wTricked_evalMod_eq_shiftedRepresentative hModulus]

lemma affineRepresentativeValue_natAbs_le
    {arity modulus coefficientBound : ℕ} (hModulus : 0 < modulus)
    {form : AffineForm arity} (hForm : form.CoefficientsBounded coefficientBound)
    (point : Fin arity → ZMod modulus) :
    (affineRepresentativeValue form point).natAbs ≤
      coefficientBound * ((arity + 1) * modulus) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  rcases hForm with ⟨hConstant, hCoefficient⟩
  have hTerm (index : Fin arity) :
      (form.coefficient index * (point index).val).natAbs ≤
        coefficientBound * modulus := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hCoefficient index)
      (Nat.le_of_lt (ZMod.val_lt (point index)))
  have hConstantGrowth : coefficientBound ≤ coefficientBound * modulus := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left coefficientBound hModulus
  unfold affineRepresentativeValue AffineForm.evalInt
  calc
    (form.constant +
        ∑ index, form.coefficient index * (point index).val).natAbs ≤
        form.constant.natAbs +
          (∑ index, form.coefficient index * (point index).val).natAbs :=
      Int.natAbs_add_le _ _
    _ ≤ coefficientBound +
        ∑ index, (form.coefficient index * (point index).val).natAbs :=
      Nat.add_le_add hConstant (Int.natAbs_sum_le _ _)
    _ ≤ coefficientBound + ∑ _index : Fin arity, coefficientBound * modulus :=
      Nat.add_le_add_left (Finset.sum_le_sum fun index hIndex => hTerm index) _
    _ = coefficientBound + arity * (coefficientBound * modulus) := by simp
    _ ≤ coefficientBound * modulus + arity * (coefficientBound * modulus) :=
      Nat.add_le_add_right hConstantGrowth _
    _ = coefficientBound * ((arity + 1) * modulus) := by ring

lemma affineWrapQuotient_natAbs_lt
    {arity modulus coefficientBound : ℕ} (hModulus : 0 < modulus)
    {form : AffineForm arity} (hForm : form.CoefficientsBounded coefficientBound)
    (point : Fin arity → ZMod modulus) :
    (affineWrapQuotient modulus form point).natAbs <
      affineWrapBound arity coefficientBound := by
  have hValue := affineRepresentativeValue_natAbs_le hModulus hForm point
  have hValueReassociated :
      (affineRepresentativeValue form point).natAbs ≤
        modulus * (coefficientBound * (arity + 1)) := by
    calc
      (affineRepresentativeValue form point).natAbs ≤
          coefficientBound * ((arity + 1) * modulus) := hValue
      _ = modulus * (coefficientBound * (arity + 1)) := by ring
  have hDiv :
      (affineRepresentativeValue form point).natAbs / modulus ≤
        coefficientBound * (arity + 1) :=
    Nat.div_le_of_le_mul hValueReassociated
  unfold affineWrapQuotient affineWrapBound
  rw [Int.natAbs_ediv, Int.natAbs_natCast]
  split_ifs <;> omega

end Submission.SieveWrap
