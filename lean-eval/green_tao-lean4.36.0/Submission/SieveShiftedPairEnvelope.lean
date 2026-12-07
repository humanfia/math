import Submission.SieveShiftedPairAllocation

open scoped BigOperators

namespace Submission.SieveShiftedPairEnvelope

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairAllocation

lemma prime_dvd_pairRepresentativeDifference_of_mem_support
    {ambient terms prime : ℕ} {shifts : Fin terms → ZMod ambient}
    {assignment : Fin terms → ℕ × ℕ} {pair : Fin terms × Fin terms}
    (hPrime : prime ∈ shiftedPairPrimeSupport shifts assignment pair) :
    prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) := by
  rw [shiftedPairPrimeSupport, Finset.mem_filter] at hPrime
  change prime ∣ Int.natAbs (((shifts pair.1).val : ℤ) - (shifts pair.2).val)
  rw [prime_dvd_shiftRepresentativeDifference_iff]
  exact hPrime.2.2.2

noncomputable def shiftedPairExceptionalEnvelope
    (level terms wModulus difference : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    |assignmentCoefficient level assignment| *
      ∑ prime ∈ (assignmentLcm assignment).primeFactors.filter
          (fun prime => prime ∣ difference),
        shiftedExceptionalCollisionPrimeWeight assignment prime

lemma shiftedPairExceptionalEnvelope_nonnegative
    (level terms wModulus difference : ℕ) :
    0 ≤ shiftedPairExceptionalEnvelope level terms wModulus difference := by
  unfold shiftedPairExceptionalEnvelope
  apply Finset.sum_nonneg
  intro assignment hAssignment
  apply mul_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun prime hPrime =>
    shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime

theorem shiftedPairPrimeSum_le_exceptionalEnvelopeSum
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) (pair : Fin terms × Fin terms) :
    (∑ prime ∈ shiftedPairPrimeSupport shifts assignment pair,
        shiftedExceptionalCollisionPrimeWeight assignment prime) ≤
      ∑ prime ∈ (assignmentLcm assignment).primeFactors.filter
          (fun prime => prime ∣
            shiftRepresentativeDifference (shifts pair.1) (shifts pair.2)),
        shiftedExceptionalCollisionPrimeWeight assignment prime := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro prime hPrime
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp hPrime).1,
      prime_dvd_pairRepresentativeDifference_of_mem_support hPrime⟩
  · intro prime hPrimeLarge hPrimeSmall
    exact shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime

theorem shiftedSignedPairExceptionalBound_le_pairEnvelopes
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSignedPairExceptionalBound level wModulus shifts ≤
      ∑ pair ∈ distinctFormPairs terms,
        shiftedPairExceptionalEnvelope level terms wModulus
          (shiftRepresentativeDifference (shifts pair.1) (shifts pair.2)) := by
  rw [shiftedSignedPairExceptionalBound]
  simp_rw [shiftedPairwiseExceptionalExpansion_eq_pairSums, mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro pair hPair
  unfold shiftedPairExceptionalEnvelope
  apply Finset.sum_le_sum
  intro assignment hAssignment
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact shiftedPairPrimeSum_le_exceptionalEnvelopeSum shifts assignment pair

end Submission.SieveShiftedPairEnvelope
