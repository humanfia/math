import Submission.SieveShiftedLocalBound

open scoped BigOperators

namespace Submission.SieveShiftedPrimeProduct

open Finset
open Submission.FiniteAverage
open Submission.SieveCollisionDensityBound
open Submission.SieveCollisionSupport
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveHyperplane
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound

noncomputable def shiftedPrimeLocalMajorant {terms : ℕ} (prime : ℕ)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  if (primeSelectedIndices prime assignment).card = 0 then 1 else (1 : ℝ) / prime

lemma shiftedPrimeLocalMajorant_nonnegative {terms prime : ℕ}
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPrimeLocalMajorant prime assignment := by
  unfold shiftedPrimeLocalMajorant
  split_ifs <;> positivity

theorem shifted_primeDensity_eq_one_div_of_selected_card_eq_one
    {ambient terms level prime wModulus residue : ℕ}
    (hPrime : prime.Prime) (hPrimeW : ¬prime ∣ wModulus)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hOne : (primeSelectedIndices prime assignment).card = 1) :
    sieveConfigurationDensity hPrime.pos wModulus residue (shiftedFamily shifts)
        (primePowerAssignment prime assignment) = 1 / prime := by
  obtain ⟨selected, hSelected⟩ := Finset.card_eq_one.mp hOne
  unfold sieveConfigurationDensity simultaneousDivisibilityDensity
  have hFunction :
      (fun point : Fin 1 → ZMod prime =>
        assignmentIndicator (primePowerAssignment prime assignment)
          (wTrickedFormValue wModulus residue (shiftedFamily shifts) point)) =
      fun point => divisibilityIndicator prime
        (wModulus * ((shiftedFamily shifts selected).evalMod point).val + residue) := by
    funext point
    rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment,
      hSelected]
    simp [wTrickedFormValue]
  rw [hFunction]
  exact configurationAverage_wTricked_divisibilityIndicator hPrime hPrimeW
    (shiftedFamily shifts selected)
      (shiftedFamily_hasNonzeroLinearPartMod hPrime shifts selected)

theorem shifted_assignmentPrimeLocalDensity_eq_independent_of_card_eq_one
    {ambient terms level wModulus residue prime : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hCoprime : AssignmentWCoprime wModulus assignment)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors)
    (hCard : (primeSelectedIndices prime assignment).card = 1) :
    assignmentPrimeLocalDensity wModulus residue (shiftedFamily shifts) assignment prime =
      assignmentPrimeIndependentDensity assignment prime := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
    hCoprime hPrime hSelected
  rw [assignmentPrimeLocalDensity, dif_pos hPrime,
    assignmentPrimeIndependentDensity, hCard, pow_one]
  exact shifted_primeDensity_eq_one_div_of_selected_card_eq_one
    hPrime hPrimeW shifts assignment hAssignment hCard

theorem shifted_assignmentPrimeLocalDensity_le_majorant
    {ambient terms level wModulus residue prime : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hCoprime : AssignmentWCoprime wModulus assignment)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    assignmentPrimeLocalDensity wModulus residue (shiftedFamily shifts) assignment prime ≤
      shiftedPrimeLocalMajorant prime assignment := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hCard : (primeSelectedIndices prime assignment).card ≠ 0 :=
    Finset.card_ne_zero.mpr hSelected
  have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
    hCoprime hPrime hSelected
  rw [assignmentPrimeLocalDensity, dif_pos hPrime,
    shiftedPrimeLocalMajorant, if_neg hCard]
  exact shifted_primeDensity_le_one_div hPrime hPrimeW shifts assignment
    hAssignment hSelected

theorem shifted_assignmentPrimeIndependentDensity_le_majorant
    {terms level prime : ℕ} (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    assignmentPrimeIndependentDensity assignment prime ≤
      shiftedPrimeLocalMajorant prime assignment := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hCardPositive : 0 < (primeSelectedIndices prime assignment).card :=
    Finset.card_pos.mpr hSelected
  have hBaseNonnegative : 0 ≤ (1 : ℝ) / prime := by positivity
  have hBaseOne : (1 : ℝ) / prime ≤ 1 := one_div_prime_le_one hPrime
  unfold assignmentPrimeIndependentDensity shiftedPrimeLocalMajorant
  rw [if_neg (by omega : (primeSelectedIndices prime assignment).card ≠ 0)]
  simpa only [pow_one] using
    (pow_le_pow_of_le_one hBaseNonnegative hBaseOne hCardPositive)

theorem shifted_assignmentPrimeDensityDifference_le
    {ambient terms level wModulus residue prime : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hCoprime : AssignmentWCoprime wModulus assignment)
    (hPrimeMember : prime ∈ (assignmentLcm assignment).primeFactors) :
    |assignmentPrimeLocalDensity wModulus residue (shiftedFamily shifts) assignment prime -
        assignmentPrimeIndependentDensity assignment prime| ≤
      if 2 ≤ (primeSelectedIndices prime assignment).card then
        shiftedPrimeLocalInteractionBound prime shifts assignment
      else 0 := by
  have hPrime := Nat.prime_of_mem_primeFactors hPrimeMember
  have hSelected := selectedIndices_nonempty_of_primeFactor hAssignment
    ⟨prime, hPrimeMember⟩
  have hPrimeW := prime_not_dvd_modulus_of_assignmentWCoprime
    hCoprime hPrime hSelected
  by_cases hTwo : 2 ≤ (primeSelectedIndices prime assignment).card
  · rw [if_pos hTwo, assignmentPrimeLocalDensity, dif_pos hPrime]
    exact shifted_primeDensity_difference_le_localInteractionBound
      hPrime hPrimeW shifts assignment hAssignment hTwo
  · rw [if_neg hTwo]
    have hCard : (primeSelectedIndices prime assignment).card = 1 := by
      have hSelectedNat : (primeSelectedIndices prime assignment).Nonempty := by
        simpa using hSelected
      have hPositive := Finset.card_pos.mpr hSelectedNat
      omega
    rw [shifted_assignmentPrimeLocalDensity_eq_independent_of_card_eq_one
      shifts assignment hAssignment hCoprime hPrimeMember hCard, sub_self, abs_zero]

theorem shifted_assignmentDensityDifference_le_primeSum
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hCoprime : AssignmentWCoprime wModulus assignment) :
    |assignmentLocalDensity wModulus residue (shiftedFamily shifts) assignment
          (mem_squarefreeDivisorAssignments.mp hAssignment).1 -
        independentAssignmentDensity wModulus assignment| ≤
      ∑ prime ∈ collisionPrimeSupport assignment,
        shiftedPrimeLocalInteractionBound prime shifts assignment *
          ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
            shiftedPrimeLocalMajorant other assignment := by
  rw [assignmentLocalDensity_eq_primeProduct (shiftedFamily shifts) assignment hAssignment,
    independentAssignmentDensity_eq_primeProduct hAssignment hCoprime]
  calc
    |(∏ prime ∈ (assignmentLcm assignment).primeFactors,
          assignmentPrimeLocalDensity wModulus residue
            (shiftedFamily shifts) assignment prime) -
        ∏ prime ∈ (assignmentLcm assignment).primeFactors,
          assignmentPrimeIndependentDensity assignment prime| ≤
        ∑ prime ∈ (assignmentLcm assignment).primeFactors,
          |assignmentPrimeLocalDensity wModulus residue
                (shiftedFamily shifts) assignment prime -
              assignmentPrimeIndependentDensity assignment prime| *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              shiftedPrimeLocalMajorant other assignment := by
      apply abs_prod_sub_prod_le_sum_erase
      · intro prime hPrime
        exact assignmentPrimeLocalDensity_nonnegative (shiftedFamily shifts) assignment
      · intro prime hPrime
        exact assignmentPrimeIndependentDensity_nonnegative assignment
      · intro prime hPrime
        exact shifted_assignmentPrimeLocalDensity_le_majorant shifts assignment
          hAssignment hCoprime hPrime
      · intro prime hPrime
        exact shifted_assignmentPrimeIndependentDensity_le_majorant assignment
          hAssignment hPrime
    _ ≤ ∑ prime ∈ (assignmentLcm assignment).primeFactors,
          (if 2 ≤ (primeSelectedIndices prime assignment).card then
              shiftedPrimeLocalInteractionBound prime shifts assignment
            else 0) *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              shiftedPrimeLocalMajorant other assignment := by
      apply Finset.sum_le_sum
      intro prime hPrimeMember
      apply mul_le_mul_of_nonneg_right
      · exact shifted_assignmentPrimeDensityDifference_le shifts assignment
          hAssignment hCoprime hPrimeMember
      · exact Finset.prod_nonneg fun other hOther =>
          shiftedPrimeLocalMajorant_nonnegative assignment
    _ = ∑ prime ∈ collisionPrimeSupport assignment,
          shiftedPrimeLocalInteractionBound prime shifts assignment *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              shiftedPrimeLocalMajorant other assignment := by
      unfold collisionPrimeSupport
      rw [Finset.sum_filter]
      simp only [ite_mul, zero_mul]

end Submission.SieveShiftedPrimeProduct
