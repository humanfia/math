import Submission.SieveShiftedRefinedMajorant

open scoped BigOperators

namespace Submission.SieveShiftedRefinedPrimeProduct

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveLocalPrime
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedPrimeProduct
open Submission.SieveShiftedRefinedMajorant

lemma shiftedPrimeRefinedMajorant_le_coarse
    {ambient terms prime : ℕ} (hPrime : prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedPrimeRefinedMajorant prime shifts assignment ≤
      shiftedPrimeLocalMajorant prime assignment := by
  unfold shiftedPrimeRefinedMajorant shiftedPrimeLocalMajorant
  by_cases hZero : (primeSelectedIndices prime assignment).card = 0
  · rw [if_pos hZero, if_pos hZero]
  · rw [if_neg hZero, if_neg hZero]
    by_cases hOne : (primeSelectedIndices prime assignment).card = 1
    · rw [if_pos hOne]
    · rw [if_neg hOne]
      by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
      · rw [if_pos hCollision]
      · rw [if_neg hCollision]
        have hBaseNonnegative : 0 ≤ (1 : ℝ) / prime := by positivity
        have hBaseOne : (1 : ℝ) / prime ≤ 1 := one_div_prime_le_one hPrime
        nlinarith [sq_nonneg ((1 : ℝ) / prime)]

theorem shifted_assignmentDensityDifference_le_refinedPrimeSum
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
            shiftedPrimeRefinedMajorant other shifts assignment := by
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
              shiftedPrimeRefinedMajorant other shifts assignment := by
      apply abs_prod_sub_prod_le_sum_erase
      · intro prime hPrime
        exact assignmentPrimeLocalDensity_nonnegative (shiftedFamily shifts) assignment
      · intro prime hPrime
        exact assignmentPrimeIndependentDensity_nonnegative assignment
      · intro prime hPrime
        exact shifted_assignmentPrimeLocalDensity_le_refinedMajorant shifts assignment
          hAssignment hCoprime hPrime
      · intro prime hPrime
        exact shifted_assignmentPrimeIndependentDensity_le_refinedMajorant
          (Nat.prime_of_mem_primeFactors hPrime) shifts assignment hAssignment hPrime
    _ ≤ ∑ prime ∈ (assignmentLcm assignment).primeFactors,
          (if 2 ≤ (primeSelectedIndices prime assignment).card then
              shiftedPrimeLocalInteractionBound prime shifts assignment
            else 0) *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              shiftedPrimeRefinedMajorant other shifts assignment := by
      apply Finset.sum_le_sum
      intro prime hPrimeMember
      apply mul_le_mul_of_nonneg_right
      · exact shifted_assignmentPrimeDensityDifference_le shifts assignment
          hAssignment hCoprime hPrimeMember
      · exact Finset.prod_nonneg fun other hOther =>
          shiftedPrimeRefinedMajorant_nonnegative shifts assignment
    _ = ∑ prime ∈ collisionPrimeSupport assignment,
          shiftedPrimeLocalInteractionBound prime shifts assignment *
            ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
              shiftedPrimeRefinedMajorant other shifts assignment := by
      unfold collisionPrimeSupport
      rw [Finset.sum_filter]
      simp only [ite_mul, zero_mul]

end Submission.SieveShiftedRefinedPrimeProduct
