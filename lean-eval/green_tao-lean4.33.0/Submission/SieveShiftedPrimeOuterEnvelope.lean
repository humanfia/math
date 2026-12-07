import Submission.SieveShiftedPairEnvelope
import Submission.SieveSignedPrimeOuter

open scoped BigOperators

namespace Submission.SieveShiftedPrimeOuterEnvelope

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveShiftedPairAllocation
open Submission.SieveShiftedPairEnvelope
open Submission.SieveSignedPrimeOuter

noncomputable def shiftedExceptionalPrimeCoefficient
    (level terms wModulus prime : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    if prime ∈ (assignmentLcm assignment).primeFactors then
      |assignmentCoefficient level assignment| *
        shiftedExceptionalCollisionPrimeWeight assignment prime
    else 0

lemma shiftedExceptionalPrimeCoefficient_nonnegative
    (level terms wModulus prime : ℕ) :
    0 ≤ shiftedExceptionalPrimeCoefficient level terms wModulus prime := by
  unfold shiftedExceptionalPrimeCoefficient
  apply Finset.sum_nonneg
  intro assignment hAssignment
  split_ifs
  · exact mul_nonneg (abs_nonneg _)
      (shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime)
  · exact le_rfl

theorem shiftedPairExceptionalEnvelope_eq_primeOuter
    (level terms wModulus difference : ℕ) :
    shiftedPairExceptionalEnvelope level terms wModulus difference =
      ∑ prime ∈ assignmentPrimeRange level terms,
        if prime ∣ difference then
          shiftedExceptionalPrimeCoefficient level terms wModulus prime
        else 0 := by
  unfold shiftedPairExceptionalEnvelope shiftedExceptionalPrimeCoefficient
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  calc
    (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
        ∑ prime ∈ (assignmentLcm assignment).primeFactors,
          |assignmentCoefficient level assignment| *
            (if prime ∣ difference then
              shiftedExceptionalCollisionPrimeWeight assignment prime else 0)) =
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
          ∑ prime ∈ assignmentPrimeRange level terms,
            if prime ∈ (assignmentLcm assignment).primeFactors then
              |assignmentCoefficient level assignment| *
                (if prime ∣ difference then
                  shiftedExceptionalCollisionPrimeWeight assignment prime else 0)
            else 0 := by
      apply Finset.sum_congr rfl
      intro assignment hAssignment
      exact sum_assignmentPrimeFactors_eq_range
        (mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment).1 _
    _ = ∑ prime ∈ assignmentPrimeRange level terms,
          ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
            if prime ∈ (assignmentLcm assignment).primeFactors then
              |assignmentCoefficient level assignment| *
                (if prime ∣ difference then
                  shiftedExceptionalCollisionPrimeWeight assignment prime else 0)
            else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ prime ∈ assignmentPrimeRange level terms,
          if prime ∣ difference then
            ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
              if prime ∈ (assignmentLcm assignment).primeFactors then
                |assignmentCoefficient level assignment| *
                  shiftedExceptionalCollisionPrimeWeight assignment prime
              else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro prime hPrime
      by_cases hDvd : prime ∣ difference
      · simp [hDvd]
      · simp [hDvd]

end Submission.SieveShiftedPrimeOuterEnvelope
