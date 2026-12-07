import Submission.SieveShiftedSqrtAllocatedSubset
import Submission.SieveShiftedPairChoiceExpansion

open scoped BigOperators

namespace Submission.SieveShiftedSqrtPairChoice

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairChoiceExpansion
open Submission.SieveShiftedSqrtPairEnvelope

noncomputable def shiftedPrimeSqrtPairDivisorWeight
    {ambient terms : ℕ} (prime : ℕ) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  if prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
    shiftedPrimeCollisionSqrtDecay prime
  else 0

noncomputable def shiftedSqrtPairChoiceWeight
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∏ prime : {prime // prime ∈ subset},
    shiftedPrimeSqrtPairDivisorWeight (prime : ℕ) (choice prime) shifts

lemma shiftedPrimeSqrtPairDivisorWeight_nonnegative
    {ambient terms : ℕ} (prime : ℕ) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedPrimeSqrtPairDivisorWeight prime pair shifts := by
  unfold shiftedPrimeSqrtPairDivisorWeight
  split_ifs
  · exact shiftedPrimeCollisionSqrtDecay_nonnegative prime
  · exact le_rfl

lemma shiftedSqrtPairChoiceWeight_nonnegative
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedSqrtPairChoiceWeight subset choice shifts := by
  unfold shiftedSqrtPairChoiceWeight
  exact Finset.prod_nonneg fun prime hPrime =>
    shiftedPrimeSqrtPairDivisorWeight_nonnegative prime (choice prime) shifts

theorem shifted_sqrtPairCollisionEnvelope_product_eq_choiceSum
    {ambient terms : ℕ} (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ subset, shiftedPrimeSqrtPairCollisionEnvelope prime shifts) =
      ∑ choice ∈ shiftedPairChoices subset terms,
        shiftedSqrtPairChoiceWeight subset choice shifts := by
  rw [← Finset.prod_coe_sort subset]
  unfold shiftedPrimeSqrtPairCollisionEnvelope shiftedPairChoices
    shiftedSqrtPairChoiceWeight shiftedPrimeSqrtPairDivisorWeight
  exact Finset.prod_univ_sum
    (fun _prime : {prime // prime ∈ subset} => distinctFormPairs terms)
    (fun prime pair =>
      if (prime : ℕ) ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
        shiftedPrimeCollisionSqrtDecay (prime : ℕ)
      else 0)

end Submission.SieveShiftedSqrtPairChoice
