import Submission.SieveShiftedPairChoiceEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedChoiceDecay

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedPairChoiceEnvelope
open Submission.SieveShiftedRefinedDecomposition
open Submission.SieveShiftedRefinedSubsetExpansion
open Submission.SieveShiftedSqrtAllocatedSubset
open Submission.SieveShiftedSqrtPairEnvelope

noncomputable def shiftedChoiceMultiplicitySqrtDecay
    (terms prime : ℕ) : ℝ :=
  (distinctFormPairs terms).card * shiftedPrimeCollisionSqrtDecay prime

noncomputable def shiftedChoiceDecayedSubsetCoefficient
    {terms : ℕ} (support subset : Finset ℕ)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  (∏ prime ∈ subset, shiftedChoiceMultiplicitySqrtDecay terms prime) *
    ∏ prime ∈ support \ subset,
      shiftedPrimeGenericBaseline prime assignment

lemma shiftedChoiceMultiplicitySqrtDecay_nonnegative
    (terms prime : ℕ) :
    0 ≤ shiftedChoiceMultiplicitySqrtDecay terms prime := by
  unfold shiftedChoiceMultiplicitySqrtDecay
  exact mul_nonneg (by positivity)
    (shiftedPrimeCollisionSqrtDecay_nonnegative prime)

lemma shiftedChoiceDecayedSubsetCoefficient_nonnegative
    {terms : ℕ} (support subset : Finset ℕ)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedChoiceDecayedSubsetCoefficient support subset assignment := by
  unfold shiftedChoiceDecayedSubsetCoefficient
  exact mul_nonneg
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedChoiceMultiplicitySqrtDecay_nonnegative terms prime)
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedPrimeGenericBaseline_nonnegative assignment)

theorem shiftedChoiceMultiplicitySqrtDecay_product_eq
    (terms : ℕ) (subset : Finset ℕ) :
    (∏ prime ∈ subset, shiftedChoiceMultiplicitySqrtDecay terms prime) =
      ((distinctFormPairs terms).card ^ subset.card : ℕ) *
        ∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime := by
  unfold shiftedChoiceMultiplicitySqrtDecay
  rw [Finset.prod_mul_distrib]
  simp

theorem shifted_retainedSqrtDecay_mul_pairEnvelopeProduct_le_choiceDecay
    {ambient terms : ℕ} (subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient) :
    ((∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
        ∏ prime ∈ subset,
          Submission.SieveShiftedSqrtPairEnvelope.shiftedPrimeSqrtPairCollisionEnvelope
            prime shifts) ≤
      (∏ prime ∈ subset, shiftedChoiceMultiplicitySqrtDecay terms prime) *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  calc
    ((∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
        ∏ prime ∈ subset,
          Submission.SieveShiftedSqrtPairEnvelope.shiftedPrimeSqrtPairCollisionEnvelope
            prime shifts) ≤
        (∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
          (((distinctFormPairs terms).card ^ subset.card : ℕ) *
            shiftedSqrtPairDivisorEnvelopeProduct shifts) := by
      apply mul_le_mul_of_nonneg_left
        (shifted_sqrtPairCollisionEnvelope_product_le_choiceMultiplicity_mul_divisorEnvelope
          subset hPrimes shifts)
      exact Finset.prod_nonneg fun prime hPrime =>
        shiftedPrimeCollisionSqrtDecay_nonnegative prime
    _ = (∏ prime ∈ subset, shiftedChoiceMultiplicitySqrtDecay terms prime) *
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      rw [shiftedChoiceMultiplicitySqrtDecay_product_eq]
      ring

theorem shiftedSqrtPairAllocatedSubsetFactor_le_choiceDecay
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedSqrtPairAllocatedSubsetFactor support subset shifts assignment ≤
      shiftedChoiceDecayedSubsetCoefficient support subset assignment *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  unfold shiftedSqrtPairAllocatedSubsetFactor
    shiftedChoiceDecayedSubsetCoefficient
  calc
    (((∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
          ∏ prime ∈ subset,
            Submission.SieveShiftedSqrtPairEnvelope.shiftedPrimeSqrtPairCollisionEnvelope
              prime shifts) *
        ∏ prime ∈ support \ subset,
          shiftedPrimeGenericBaseline prime assignment) ≤
        ((∏ prime ∈ subset, shiftedChoiceMultiplicitySqrtDecay terms prime) *
          shiftedSqrtPairDivisorEnvelopeProduct shifts) *
        ∏ prime ∈ support \ subset,
          shiftedPrimeGenericBaseline prime assignment := by
      apply mul_le_mul_of_nonneg_right
        (shifted_retainedSqrtDecay_mul_pairEnvelopeProduct_le_choiceDecay
          subset hPrimes shifts)
      exact Finset.prod_nonneg fun prime hPrime =>
        shiftedPrimeGenericBaseline_nonnegative assignment
    _ = ((∏ prime ∈ subset, shiftedChoiceMultiplicitySqrtDecay terms prime) *
          ∏ prime ∈ support \ subset,
            shiftedPrimeGenericBaseline prime assignment) *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      ring

theorem shiftedCollisionSubsetFactor_le_choiceDecay
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedCollisionSubsetFactor support subset shifts assignment ≤
      shiftedChoiceDecayedSubsetCoefficient support subset assignment *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  exact (shiftedCollisionSubsetFactor_le_sqrtPairAllocated
    support subset hPrimes shifts assignment).trans
      (shiftedSqrtPairAllocatedSubsetFactor_le_choiceDecay
        support subset hPrimes shifts assignment)

end Submission.SieveShiftedChoiceDecay
