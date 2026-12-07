import Submission.SieveShiftedPairAllocatedSubset

open scoped BigOperators

namespace Submission.SieveShiftedPairChoiceExpansion

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairCollisionBonus

abbrev ShiftedPairChoice (subset : Finset ℕ) (terms : ℕ) :=
  {prime // prime ∈ subset} → Fin terms × Fin terms

noncomputable def shiftedPairChoices (subset : Finset ℕ) (terms : ℕ) :
    Finset (ShiftedPairChoice subset terms) :=
  Fintype.piFinset fun _prime : {prime // prime ∈ subset} => distinctFormPairs terms

noncomputable def shiftedPrimePairDivisorWeight
    {ambient terms : ℕ} (prime : ℕ) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  if prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
    (1 : ℝ) / prime
  else 0

noncomputable def shiftedPairChoiceWeight
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∏ prime : {prime // prime ∈ subset},
    shiftedPrimePairDivisorWeight (prime : ℕ) (choice prime) shifts

lemma mem_shiftedPairChoices_iff
    {subset : Finset ℕ} {terms : ℕ} {choice : ShiftedPairChoice subset terms} :
    choice ∈ shiftedPairChoices subset terms ↔
      ∀ prime, choice prime ∈ distinctFormPairs terms := by
  simp [shiftedPairChoices]

lemma shiftedPrimePairDivisorWeight_nonnegative
    {ambient terms : ℕ} (prime : ℕ) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedPrimePairDivisorWeight prime pair shifts := by
  unfold shiftedPrimePairDivisorWeight
  split_ifs <;> positivity

lemma shiftedPairChoiceWeight_nonnegative
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedPairChoiceWeight subset choice shifts := by
  unfold shiftedPairChoiceWeight
  exact Finset.prod_nonneg fun prime hPrime =>
    shiftedPrimePairDivisorWeight_nonnegative prime (choice prime) shifts

theorem shifted_pairCollisionEnvelope_product_eq_choiceSum
    {ambient terms : ℕ} (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ subset, shiftedPrimePairCollisionEnvelope prime shifts) =
      ∑ choice ∈ shiftedPairChoices subset terms,
        shiftedPairChoiceWeight subset choice shifts := by
  rw [← Finset.prod_coe_sort subset]
  unfold shiftedPrimePairCollisionEnvelope shiftedPairChoices
    shiftedPairChoiceWeight shiftedPrimePairDivisorWeight
  exact Finset.prod_univ_sum
    (fun _prime : {prime // prime ∈ subset} => distinctFormPairs terms)
    (fun prime pair =>
      if (prime : ℕ) ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
        (1 : ℝ) / (prime : ℕ)
      else 0)

end Submission.SieveShiftedPairChoiceExpansion
