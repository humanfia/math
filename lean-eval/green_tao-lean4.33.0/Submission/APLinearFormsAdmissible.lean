import Submission.APLinearForms

namespace Submission.APLinearFormsAdmissible

open Finset
open Submission.LinearForms
open Submission.LinearForms.AffineForm
open Submission.SieveExceptionalPrime
open Submission.APLinearForms

lemma int_fin_sub_ne {length : ℕ} {first second : Fin length}
    (hDifferent : first ≠ second) :
    (first.val : ℤ) - second.val ≠ 0 := by
  omega

lemma intCast_fin_sub_ne_zero {length modulus : ℕ}
    {first second : Fin length} (hDifferent : first ≠ second)
    (hLengthModulus : length < modulus) :
    (((first.val : ℤ) - second.val : ℤ) : ZMod modulus) ≠ 0 := by
  apply intCast_ne_zero_of_natAbs_lt (int_fin_sub_ne hDifferent)
  exact (int_fin_sub_natAbs_lt first second).trans hLengthModulus

lemma apBlowupForm_hasNonzeroLinearPartMod
    {length modulus : ℕ} (hLength : 2 ≤ length)
    (hLengthModulus : length < modulus)
    (address : APBlowupAddress length) :
    HasNonzeroLinearPartMod (N := modulus) (apBlowupForm address) := by
  have hCard : 1 < (Finset.univ : Finset (Fin length)).card := by
    simp
    omega
  obtain ⟨index, _hIndexMem, hIndex⟩ :=
    Finset.exists_mem_ne hCard address.1
  refine ⟨apBlowupCoordinate index (address.2 ⟨index, hIndex⟩), ?_⟩
  rw [apBlowupForm_coefficient_selected address index hIndex]
  exact intCast_fin_sub_ne_zero hIndex hLengthModulus

theorem apBlowupForms_not_proportionalMod
    {length modulus : ℕ} [Fact modulus.Prime] (hLengthModulus : length < modulus)
    (first second : APBlowupAddress length) (hDifferent : first ≠ second) :
    ¬LinearPartsProportionalMod (N := modulus)
      (apBlowupForm first) (apBlowupForm second) := by
  intro hProportional
  rcases first with ⟨firstOmitted, firstChoice⟩
  rcases second with ⟨secondOmitted, secondChoice⟩
  by_cases hOmitted : firstOmitted = secondOmitted
  · subst secondOmitted
    have hChoice : firstChoice ≠ secondChoice := by
      intro hEqual
      apply hDifferent
      congr
    obtain ⟨index, hCopy⟩ := Function.ne_iff.mp hChoice
    let firstCoordinate := apBlowupCoordinate index.1 (firstChoice index)
    let secondCoordinate := apBlowupCoordinate index.1 (secondChoice index)
    have hIdentity := hProportional firstCoordinate secondCoordinate
    have hIndex : index.1 ≠ firstOmitted := index.2
    rw [apBlowupForm_coefficient_selected
        (⟨firstOmitted, firstChoice⟩ : APBlowupAddress length) index.1 hIndex,
      apBlowupForm_coefficient_selected
        (⟨firstOmitted, secondChoice⟩ : APBlowupAddress length) index.1 hIndex,
      apBlowupForm_coefficient_unselected
        (⟨firstOmitted, firstChoice⟩ : APBlowupAddress length) index.1 hIndex
          (secondChoice index) hCopy.symm,
      apBlowupForm_coefficient_unselected
        (⟨firstOmitted, secondChoice⟩ : APBlowupAddress length) index.1 hIndex
          (firstChoice index) hCopy] at hIdentity
    have hCoefficient :
        ((((index.1.val : ℤ) - firstOmitted.val : ℤ) : ZMod modulus)) ≠ 0 :=
      intCast_fin_sub_ne_zero hIndex hLengthModulus
    exact (mul_ne_zero hCoefficient hCoefficient) (by simpa using hIdentity)
  · let firstCoordinate := apBlowupCoordinate firstOmitted
      (secondChoice ⟨firstOmitted, hOmitted⟩)
    let secondCoordinate := apBlowupCoordinate secondOmitted
      (firstChoice ⟨secondOmitted, Ne.symm hOmitted⟩)
    have hIdentity := hProportional firstCoordinate secondCoordinate
    rw [apBlowupForm_coefficient_omitted
        (⟨firstOmitted, firstChoice⟩ : APBlowupAddress length)
          (secondChoice ⟨firstOmitted, hOmitted⟩),
      apBlowupForm_coefficient_omitted
        (⟨secondOmitted, secondChoice⟩ : APBlowupAddress length)
          (firstChoice ⟨secondOmitted, Ne.symm hOmitted⟩),
      apBlowupForm_coefficient_selected
        (⟨firstOmitted, firstChoice⟩ : APBlowupAddress length) secondOmitted
          (Ne.symm hOmitted),
      apBlowupForm_coefficient_selected
        (⟨secondOmitted, secondChoice⟩ : APBlowupAddress length) firstOmitted
          hOmitted] at hIdentity
    have hFirstCoefficient :
        ((((secondOmitted.val : ℤ) - firstOmitted.val : ℤ) : ZMod modulus)) ≠ 0 :=
      intCast_fin_sub_ne_zero (Ne.symm hOmitted) hLengthModulus
    have hSecondCoefficient :
        ((((firstOmitted.val : ℤ) - secondOmitted.val : ℤ) : ZMod modulus)) ≠ 0 :=
      intCast_fin_sub_ne_zero hOmitted hLengthModulus
    exact (mul_ne_zero hFirstCoefficient hSecondCoefficient)
      (by simpa using hIdentity.symm)

theorem apBlowupForms_admissibleMod
    {length modulus : ℕ} [Fact modulus.Prime] (hLength : 2 ≤ length)
    (hLengthModulus : length < modulus) :
    (∀ address : APBlowupAddress length,
      HasNonzeroLinearPartMod (N := modulus) (apBlowupForm address)) ∧
      ∀ first second : APBlowupAddress length, first ≠ second →
        ¬LinearPartsProportionalMod (N := modulus)
          (apBlowupForm first) (apBlowupForm second) := by
  constructor
  · exact apBlowupForm_hasNonzeroLinearPartMod hLength hLengthModulus
  · intro first second hDifferent
    exact apBlowupForms_not_proportionalMod hLengthModulus first second hDifferent

end Submission.APLinearFormsAdmissible
