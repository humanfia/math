import Submission.SieveShiftedPairFiberEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedPairChoiceEnvelope

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedPairChoiceExpansion
open Submission.SieveShiftedPairChoiceFiber
open Submission.SieveShiftedPairFiberEnvelope
open Submission.SieveShiftedSqrtPairChoice
open Submission.SieveShiftedSqrtPairEnvelope

noncomputable def shiftedSqrtPairDivisorEnvelopeProduct
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∏ pair ∈ distinctFormPairs terms,
    shiftedSqrtDivisorEnvelope
      (Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference
        (shifts pair.1) (shifts pair.2))

lemma shiftedSqrtPairDivisorEnvelopeProduct_nonnegative
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  unfold shiftedSqrtPairDivisorEnvelopeProduct
  exact Finset.prod_nonneg fun pair hPair =>
    shiftedSqrtDivisorEnvelope_nonnegative _

lemma one_le_shiftedSqrtPairDivisorEnvelopeProduct
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient) :
    1 ≤ shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  unfold shiftedSqrtPairDivisorEnvelopeProduct
  exact Finset.one_le_prod₀ fun pair hPair =>
    one_le_shiftedSqrtDivisorEnvelope _

lemma shiftedPairChoices_card (subset : Finset ℕ) (terms : ℕ) :
    (shiftedPairChoices subset terms).card =
      (distinctFormPairs terms).card ^ subset.card := by
  unfold shiftedPairChoices
  rw [Fintype.card_piFinset]
  simp

theorem shiftedSqrtPairChoiceWeight_le_divisorEnvelopeProduct
    {ambient terms : ℕ} {subset : Finset ℕ}
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    {choice : ShiftedPairChoice subset terms}
    (hChoice : choice ∈ shiftedPairChoices subset terms)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSqrtPairChoiceWeight subset choice shifts ≤
      shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  rw [shiftedSqrtPairChoiceWeight_eq_pairFiberProduct hChoice]
  unfold shiftedSqrtPairDivisorEnvelopeProduct
  apply Finset.prod_le_prod₀
  · intro pair hPair
    exact shiftedSqrtPairChoiceFiberWeight_nonnegative subset choice pair shifts
  · intro pair hPair
    exact shiftedSqrtPairChoiceFiberWeight_le_divisorEnvelope
      hPrimes choice pair shifts

theorem shiftedSqrtPairChoiceSum_le_card_mul_divisorEnvelopeProduct
    {ambient terms : ℕ} (subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient) :
    (∑ choice ∈ shiftedPairChoices subset terms,
        shiftedSqrtPairChoiceWeight subset choice shifts) ≤
      ((distinctFormPairs terms).card ^ subset.card : ℕ) *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  calc
    (∑ choice ∈ shiftedPairChoices subset terms,
        shiftedSqrtPairChoiceWeight subset choice shifts) ≤
        ∑ _choice ∈ shiftedPairChoices subset terms,
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      apply Finset.sum_le_sum
      intro choice hChoice
      exact shiftedSqrtPairChoiceWeight_le_divisorEnvelopeProduct
        hPrimes hChoice shifts
    _ = (shiftedPairChoices subset terms).card •
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      rw [Finset.sum_const]
    _ = ((distinctFormPairs terms).card ^ subset.card : ℕ) *
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      rw [nsmul_eq_mul, shiftedPairChoices_card]

theorem shifted_sqrtPairCollisionEnvelope_product_le_choiceMultiplicity_mul_divisorEnvelope
    {ambient terms : ℕ} (subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ subset, shiftedPrimeSqrtPairCollisionEnvelope prime shifts) ≤
      ((distinctFormPairs terms).card ^ subset.card : ℕ) *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  rw [shifted_sqrtPairCollisionEnvelope_product_eq_choiceSum]
  exact shiftedSqrtPairChoiceSum_le_card_mul_divisorEnvelopeProduct
    subset hPrimes shifts

end Submission.SieveShiftedPairChoiceEnvelope
