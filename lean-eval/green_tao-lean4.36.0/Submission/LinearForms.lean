import Mathlib

open scoped BigOperators Matrix

namespace Submission.LinearForms

structure AffineForm (arity : ℕ) where
  constant : ℤ
  coefficient : Fin arity → ℤ

namespace AffineForm

def evalInt {arity : ℕ} (form : AffineForm arity)
    (point : Fin arity → ℤ) : ℤ :=
  form.constant + ∑ index, form.coefficient index * point index

def evalMod {arity N : ℕ} (form : AffineForm arity)
    (point : Fin arity → ZMod N) : ZMod N :=
  form.constant + ∑ index, form.coefficient index * point index

def CoefficientsBounded {arity : ℕ} (bound : ℕ) (form : AffineForm arity) : Prop :=
  form.constant.natAbs ≤ bound ∧ ∀ index, (form.coefficient index).natAbs ≤ bound

def LinearPartsProportional {arity : ℕ}
    (first second : AffineForm arity) : Prop :=
  ∀ left right,
    first.coefficient left * second.coefficient right =
      first.coefficient right * second.coefficient left

def LinearPartsProportionalMod {arity N : ℕ}
    (first second : AffineForm arity) : Prop :=
  ∀ left right,
    (first.coefficient left : ZMod N) * second.coefficient right =
      (first.coefficient right : ZMod N) * second.coefficient left

def PairwiseNonproportional {arity forms : ℕ}
    (family : Fin forms → AffineForm arity) : Prop :=
  ∀ first second, first ≠ second →
    ¬LinearPartsProportional (family first) (family second)

def PairwiseNonproportionalMod {arity forms N : ℕ}
    (family : Fin forms → AffineForm arity) : Prop :=
  ∀ first second, first ≠ second →
    ¬LinearPartsProportionalMod (N := N) (family first) (family second)

def HasNonzeroLinearPartMod {arity N : ℕ} (form : AffineForm arity) : Prop :=
  ∃ coordinate, (form.coefficient coordinate : ZMod N) ≠ 0

def AdmissibleFamilyMod {arity forms N : ℕ}
    (family : Fin forms → AffineForm arity) : Prop :=
  (∀ index, HasNonzeroLinearPartMod (N := N) (family index)) ∧
    PairwiseNonproportionalMod (N := N) family

def FamilyCoefficientsBounded {arity forms : ℕ} (bound : ℕ)
    (family : Fin forms → AffineForm arity) : Prop :=
  ∀ index, CoefficientsBounded bound (family index)

def apForm (index : ℕ) : AffineForm 2 where
  constant := 0
  coefficient := ![(1 : ℤ), (index : ℤ)]

def apFamily (length : ℕ) : Fin length → AffineForm 2 :=
  fun index => apForm index

@[simp] lemma apForm_constant (index : ℕ) : (apForm index).constant = 0 := rfl

@[simp] lemma apForm_coefficient_zero (index : ℕ) :
    (apForm index).coefficient 0 = 1 := rfl

@[simp] lemma apForm_coefficient_one (index : ℕ) :
    (apForm index).coefficient 1 = index := rfl

@[simp] lemma evalInt_apForm (index : ℕ) (start step : ℤ) :
    (apForm index).evalInt ![start, step] = start + index * step := by
  simp [evalInt, apForm, Fin.sum_univ_two]

@[simp] lemma evalMod_apForm (N index : ℕ) (start step : ZMod N) :
    (apForm index).evalMod ![start, step] = start + index * step := by
  simp [evalMod, apForm, Fin.sum_univ_two]

lemma apForm_coefficientsBounded {index bound : ℕ} (hOne : 1 ≤ bound)
    (hIndex : index ≤ bound) : CoefficientsBounded bound (apForm index) := by
  constructor
  · simp
  · intro coordinate
    fin_cases coordinate <;> simp [hOne, hIndex]

lemma apForms_not_proportional {first second : ℕ} (hne : first ≠ second) :
    ¬LinearPartsProportional (apForm first) (apForm second) := by
  intro hProportional
  have h := hProportional 0 1
  simp only [apForm_coefficient_zero, apForm_coefficient_one, one_mul, mul_one] at h
  exact hne (Int.ofNat_inj.mp h).symm

lemma apForms_not_proportionalMod {first second k N : ℕ}
    (hFirst : first < k) (hSecond : second < k) (hkN : k < N)
    (hne : first ≠ second) :
    ¬LinearPartsProportionalMod (N := N) (apForm first) (apForm second) := by
  intro hProportional
  have h := hProportional 0 1
  simp only [apForm_coefficient_zero, apForm_coefficient_one, Int.cast_one,
    one_mul, mul_one] at h
  have hCast : (second : ZMod N) = first := by simpa using h
  have hValues := congrArg ZMod.val hCast
  have hFirstN : first < N := hFirst.trans hkN
  have hSecondN : second < N := hSecond.trans hkN
  rw [ZMod.val_natCast_of_lt hSecondN, ZMod.val_natCast_of_lt hFirstN] at hValues
  exact hne hValues.symm

lemma apForm_hasNonzeroLinearPartMod {index k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    HasNonzeroLinearPartMod (N := N) (apForm index) := by
  letI : Fact (1 < N) := ⟨by omega⟩
  refine ⟨0, ?_⟩
  simp

lemma apFamily_admissibleMod {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) :
    AdmissibleFamilyMod (N := N) (apFamily k) := by
  constructor
  · intro index
    exact apForm_hasNonzeroLinearPartMod hk hkN
  · intro first second hne
    apply apForms_not_proportionalMod first.isLt second.isLt hkN
    intro hValues
    exact hne (Fin.ext hValues)

lemma apFamily_coefficientsBounded {k bound : ℕ} (hOne : 1 ≤ bound)
    (hk : k ≤ bound) : FamilyCoefficientsBounded bound (apFamily k) := by
  intro index
  apply apForm_coefficientsBounded hOne
  exact index.isLt.le.trans hk

end AffineForm

end Submission.LinearForms
