import Submission.SieveShiftedPrimeProduct

open scoped BigOperators

namespace Submission.SieveShiftedRefinedMajorant

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveCollisionSupport
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedPrimeProduct

noncomputable def shiftedPrimeRefinedMajorant {ambient terms : ℕ}
    (prime : ℕ) (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ := by
  classical
  exact if (primeSelectedIndices prime assignment).card = 0 then 1
    else if (primeSelectedIndices prime assignment).card = 1 then (1 : ℝ) / prime
    else if SelectedShiftCollisionAtPrime prime shifts assignment then (1 : ℝ) / prime
    else ((1 : ℝ) / prime) ^ 2

lemma shiftedPrimeRefinedMajorant_nonnegative
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPrimeRefinedMajorant prime shifts assignment := by
  unfold shiftedPrimeRefinedMajorant
  split_ifs <;> positivity

theorem shifted_assignmentPrimeIndependentDensity_le_refinedMajorant
    {ambient terms level prime : ℕ} (hPrime : prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    assignmentPrimeIndependentDensity assignment prime ≤
      shiftedPrimeRefinedMajorant prime shifts assignment := by
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hPositive : 0 < (primeSelectedIndices prime assignment).card :=
    Finset.card_pos.mpr hSelected
  unfold shiftedPrimeRefinedMajorant
  rw [if_neg (by omega : (primeSelectedIndices prime assignment).card ≠ 0)]
  by_cases hOne : (primeSelectedIndices prime assignment).card = 1
  · rw [if_pos hOne]
    unfold assignmentPrimeIndependentDensity
    rw [hOne, pow_one]
  · rw [if_neg hOne]
    have hTwo : 2 ≤ (primeSelectedIndices prime assignment).card := by omega
    by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
    · rw [if_pos hCollision]
      have hSq := assignmentPrimeIndependentDensity_le_one_div_sq
        hPrime assignment hTwo
      have hBaseNonnegative : 0 ≤ (1 : ℝ) / prime := by positivity
      have hBaseOne : (1 : ℝ) / prime ≤ 1 := one_div_prime_le_one hPrime
      exact hSq.trans (by nlinarith [sq_nonneg ((1 : ℝ) / prime)])
    · rw [if_neg hCollision]
      exact assignmentPrimeIndependentDensity_le_one_div_sq hPrime assignment hTwo

theorem shifted_assignmentPrimeLocalDensity_le_refinedMajorant
    {ambient terms level wModulus residue prime : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hCoprime : AssignmentWCoprime wModulus assignment)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    assignmentPrimeLocalDensity wModulus residue (shiftedFamily shifts) assignment prime ≤
      shiftedPrimeRefinedMajorant prime shifts assignment := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hPositive : 0 < (primeSelectedIndices prime assignment).card :=
    Finset.card_pos.mpr hSelected
  have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
    hCoprime hPrime hSelected
  unfold shiftedPrimeRefinedMajorant
  rw [if_neg (by omega : (primeSelectedIndices prime assignment).card ≠ 0)]
  by_cases hOne : (primeSelectedIndices prime assignment).card = 1
  · rw [if_pos hOne]
    rw [shifted_assignmentPrimeLocalDensity_eq_independent_of_card_eq_one
      shifts assignment hAssignment hCoprime hPrimeMember hOne]
    unfold assignmentPrimeIndependentDensity
    rw [hOne, pow_one]
  · rw [if_neg hOne]
    have hTwo : 2 ≤ (primeSelectedIndices prime assignment).card := by omega
    by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
    · rw [if_pos hCollision, assignmentPrimeLocalDensity, dif_pos hPrime]
      exact shifted_primeDensity_le_one_div hPrime hPrimeW shifts assignment
        hAssignment hSelected
    · rw [if_neg hCollision, assignmentPrimeLocalDensity, dif_pos hPrime]
      obtain ⟨first, hFirst, second, hSecond, hNe⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (primeSelectedIndices prime assignment).card)
      have hShiftNe : ((shifts first).val : ZMod prime) ≠ (shifts second).val := by
        intro hShift
        exact hCollision ⟨first, hFirst, second, hSecond, hNe, hShift⟩
      rw [shifted_primeDensity_eq_zero_of_selected_ne
        (residue := residue) hPrime hPrimeW shifts assignment hAssignment
          hFirst hSecond hShiftNe]
      positivity

end Submission.SieveShiftedRefinedMajorant
