import Submission.SieveShiftedSubsetEuler

open scoped BigOperators

namespace Submission.SieveShiftedAssignmentEuler

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveExpansion
open Submission.SieveShiftedPairChoiceEnvelope
open Submission.SieveShiftedRefinedAssignmentSum
open Submission.SieveShiftedSubsetEuler

noncomputable def shiftedAssignmentDecayedEulerCoefficient
    {terms : ℕ} (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  (2 * (collisionPrimeSupport assignment).card : ℕ) *
    shiftedChoiceDecayedEulerCoefficient
      (assignmentLcm assignment).primeFactors assignment

lemma shiftedAssignmentDecayedEulerCoefficient_nonnegative
    {terms : ℕ} (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedAssignmentDecayedEulerCoefficient assignment := by
  unfold shiftedAssignmentDecayedEulerCoefficient
  exact mul_nonneg (by positivity)
    (shiftedChoiceDecayedEulerCoefficient_nonnegative _ assignment)

theorem shiftedRefinedAssignmentInteractionTerm_le_assignmentEuler
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedRefinedAssignmentInteractionTerm shifts assignment ≤
      shiftedAssignmentDecayedEulerCoefficient assignment *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  unfold shiftedRefinedAssignmentInteractionTerm
  let commonBound :=
    2 * (shiftedChoiceDecayedEulerCoefficient
      (assignmentLcm assignment).primeFactors assignment *
        shiftedSqrtPairDivisorEnvelopeProduct shifts)
  calc
    _ ≤ ∑ _prime ∈ collisionPrimeSupport assignment, commonBound := by
      apply Finset.sum_le_sum
      intro prime hPrime
      have hPrimeFactor : prime ∈ (assignmentLcm assignment).primeFactors :=
        (Finset.mem_filter.mp hPrime).1
      dsimp only [commonBound]
      apply shifted_distinguishedSubsetSum_le_choiceDecayedEuler
        (assignmentLcm assignment).primeFactors prime hPrimeFactor
      intro other hOther
      exact Nat.prime_of_mem_primeFactors hOther
    _ = (collisionPrimeSupport assignment).card • commonBound := by
      rw [Finset.sum_const]
    _ = shiftedAssignmentDecayedEulerCoefficient assignment *
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      dsimp only [commonBound]
      unfold shiftedAssignmentDecayedEulerCoefficient
      rw [nsmul_eq_mul]
      push_cast
      ring

end Submission.SieveShiftedAssignmentEuler
