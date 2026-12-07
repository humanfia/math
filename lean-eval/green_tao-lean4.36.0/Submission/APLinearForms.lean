import Submission.APLinearFormsBudget

noncomputable section

namespace Submission.APLinearForms

open Submission.LinearForms
open Submission.LinearForms.AffineForm
open Submission.Pseudorandom
open Submission.APLinearFormsBudget

abbrev APBlowupAddress (length : ℕ) :=
  Σ omitted : Fin length, ({index : Fin length // index ≠ omitted} → Fin 2)

def apBlowupCoordinate {length : ℕ} (index : Fin length) (copy : Fin 2) :
    Fin (length * 2) :=
  finProdFinEquiv (index, copy)

@[simp] lemma apBlowupCoordinate_divNat {length : ℕ}
    (index : Fin length) (copy : Fin 2) :
    (apBlowupCoordinate index copy).divNat = index := by
  have hPair := Equiv.symm_apply_apply finProdFinEquiv (index, copy)
  rw [finProdFinEquiv_symm_apply] at hPair
  exact congrArg Prod.fst hPair

@[simp] lemma apBlowupCoordinate_modNat {length : ℕ}
    (index : Fin length) (copy : Fin 2) :
    (apBlowupCoordinate index copy).modNat = copy := by
  have hPair := Equiv.symm_apply_apply finProdFinEquiv (index, copy)
  rw [finProdFinEquiv_symm_apply] at hPair
  exact congrArg Prod.snd hPair

@[simp] lemma apBlowupCoordinate_divNat_val {length : ℕ}
    (index : Fin length) (copy : Fin 2) :
    (apBlowupCoordinate index copy).divNat.val = index.val := by
  exact congrArg Fin.val (apBlowupCoordinate_divNat index copy)

def apBlowupForm {length : ℕ} (address : APBlowupAddress length) :
    AffineForm (length * 2) where
  constant := 0
  coefficient := fun coordinate =>
    if hIndex : coordinate.divNat ≠ address.1 then
      if coordinate.modNat = address.2 ⟨coordinate.divNat, hIndex⟩ then
        (coordinate.divNat.val : ℤ) - address.1.val
      else 0
    else 0

@[simp] lemma apBlowupForm_constant {length : ℕ}
    (address : APBlowupAddress length) :
    (apBlowupForm address).constant = 0 := rfl

@[simp] lemma apBlowupForm_coefficient_selected {length : ℕ}
    (address : APBlowupAddress length) (index : Fin length)
    (hIndex : index ≠ address.1) :
    (apBlowupForm address).coefficient
        (apBlowupCoordinate index (address.2 ⟨index, hIndex⟩)) =
      (index.val : ℤ) - address.1.val := by
  change (if hCoordinate :
      (apBlowupCoordinate index (address.2 ⟨index, hIndex⟩)).divNat ≠ address.1 then
    if (apBlowupCoordinate index (address.2 ⟨index, hIndex⟩)).modNat =
        address.2 ⟨(apBlowupCoordinate index
          (address.2 ⟨index, hIndex⟩)).divNat, hCoordinate⟩ then
      (((apBlowupCoordinate index
        (address.2 ⟨index, hIndex⟩)).divNat).val : ℤ) - address.1.val
    else 0
  else 0) = (index.val : ℤ) - address.1.val
  rw [apBlowupCoordinate_divNat, apBlowupCoordinate_modNat]
  simp [hIndex]

@[simp] lemma apBlowupForm_coefficient_omitted {length : ℕ}
    (address : APBlowupAddress length) (copy : Fin 2) :
    (apBlowupForm address).coefficient
        (apBlowupCoordinate address.1 copy) = 0 := by
  simp [apBlowupForm]

lemma apBlowupForm_coefficient_unselected {length : ℕ}
    (address : APBlowupAddress length) (index : Fin length)
    (hIndex : index ≠ address.1) (copy : Fin 2)
    (hCopy : copy ≠ address.2 ⟨index, hIndex⟩) :
    (apBlowupForm address).coefficient (apBlowupCoordinate index copy) = 0 := by
  simp [apBlowupForm, hIndex, hCopy]

lemma int_fin_sub_natAbs_lt {length : ℕ} (first second : Fin length) :
    ((first.val : ℤ) - second.val).natAbs < length := by
  by_cases hOrder : second.val ≤ first.val
  · rw [show (first.val : ℤ) - second.val = (first.val - second.val : ℕ) by omega]
    simp
    omega
  · rw [show (first.val : ℤ) - second.val = -(second.val - first.val : ℕ) by omega]
    simp
    omega

lemma apBlowupForm_coefficientsBounded {length : ℕ}
    (address : APBlowupAddress length) :
    CoefficientsBounded length (apBlowupForm address) := by
  constructor
  · simp
  · intro coordinate
    change (if hIndex : coordinate.divNat ≠ address.1 then
      if coordinate.modNat = address.2 ⟨coordinate.divNat, hIndex⟩ then
        (coordinate.divNat.val : ℤ) - address.1.val
      else 0
    else 0).natAbs ≤ length
    split_ifs
    · exact (int_fin_sub_natAbs_lt coordinate.divNat address.1).le
    · simp
    · simp

lemma card_APBlowupAddress_le (length : ℕ) :
    Fintype.card (APBlowupAddress length) ≤ length * 2 ^ length := by
  classical
  unfold APBlowupAddress
  rw [Fintype.card_sigma]
  calc
    (∑ omitted : Fin length,
        Fintype.card ({index : Fin length // index ≠ omitted} → Fin 2)) ≤
        ∑ _omitted : Fin length, 2 ^ length := by
      apply Finset.sum_le_sum
      intro omitted _hOmitted
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by omega)
        (by simpa using
          (Fintype.card_subtype_le fun index : Fin length => index ≠ omitted))
    _ = length * 2 ^ length := by simp

lemma apBlowup_arity_le_budget (length : ℕ) :
    length * 2 ≤ (apLinearFormsBudget length).variableCount := by
  simp [apLinearFormsBudget, Nat.mul_comm]

lemma apBlowup_forms_le_budget (length : ℕ) :
    Fintype.card (APBlowupAddress length) ≤
      (apLinearFormsBudget length).formCount := by
  simpa [apLinearFormsBudget] using card_APBlowupAddress_le length

lemma apBlowup_coefficients_bounded_budget {length : ℕ}
    (address : APBlowupAddress length) :
    CoefficientsBounded (apLinearFormsBudget length).coefficientBound
      (apBlowupForm address) := by
  simpa [apLinearFormsBudget] using apBlowupForm_coefficientsBounded address

end Submission.APLinearForms
