import Submission.SieveShiftedSqrtPairChoice

noncomputable section

open scoped BigOperators

namespace Submission.SieveShiftedPairChoiceFiber

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedPairChoiceExpansion
open Submission.SieveShiftedSqrtPairChoice

def shiftedPairChoiceFiber
    {subset : Finset ℕ} {terms : ℕ}
    (choice : ShiftedPairChoice subset terms) (pair : Fin terms × Fin terms) :
    Finset {prime // prime ∈ subset} :=
  Finset.univ.filter fun prime => choice prime = pair

noncomputable def shiftedSqrtPairChoiceFiberWeight
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∏ prime ∈ shiftedPairChoiceFiber choice pair,
    shiftedPrimeSqrtPairDivisorWeight (prime : ℕ) pair shifts

lemma mem_shiftedPairChoiceFiber
    {subset : Finset ℕ} {terms : ℕ}
    (choice : ShiftedPairChoice subset terms) (pair : Fin terms × Fin terms)
    (prime : {prime // prime ∈ subset}) :
    prime ∈ shiftedPairChoiceFiber choice pair ↔ choice prime = pair := by
  simp [shiftedPairChoiceFiber]

lemma shiftedSqrtPairChoiceFiberWeight_nonnegative
    {ambient terms : ℕ} (subset : Finset ℕ)
    (choice : ShiftedPairChoice subset terms) (pair : Fin terms × Fin terms)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedSqrtPairChoiceFiberWeight subset choice pair shifts := by
  unfold shiftedSqrtPairChoiceFiberWeight
  exact Finset.prod_nonneg fun prime hPrime =>
    shiftedPrimeSqrtPairDivisorWeight_nonnegative prime pair shifts

theorem shiftedSqrtPairChoiceWeight_eq_pairFiberProduct
    {ambient terms : ℕ} {subset : Finset ℕ}
    {choice : ShiftedPairChoice subset terms}
    (hChoice : choice ∈ shiftedPairChoices subset terms)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSqrtPairChoiceWeight subset choice shifts =
      ∏ pair ∈ distinctFormPairs terms,
        shiftedSqrtPairChoiceFiberWeight subset choice pair shifts := by
  have hMaps : ∀ prime ∈ (Finset.univ : Finset {prime // prime ∈ subset}),
      choice prime ∈ distinctFormPairs terms := by
    intro prime hPrime
    exact (mem_shiftedPairChoices_iff.mp hChoice) prime
  unfold shiftedSqrtPairChoiceWeight shiftedSqrtPairChoiceFiberWeight
    shiftedPairChoiceFiber
  calc
    (∏ prime : {prime // prime ∈ subset},
        shiftedPrimeSqrtPairDivisorWeight (prime : ℕ) (choice prime) shifts) =
        ∏ pair ∈ distinctFormPairs terms,
          ∏ prime ∈ (Finset.univ : Finset {prime // prime ∈ subset}) with choice prime = pair,
            shiftedPrimeSqrtPairDivisorWeight (prime : ℕ) (choice prime) shifts :=
      (Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset {prime // prime ∈ subset}))
        (t := distinctFormPairs terms) hMaps
        (fun prime =>
          shiftedPrimeSqrtPairDivisorWeight (prime : ℕ) (choice prime) shifts)).symm
    _ = ∏ pair ∈ distinctFormPairs terms,
          ∏ prime ∈ (Finset.univ : Finset {prime // prime ∈ subset}) with choice prime = pair,
            shiftedPrimeSqrtPairDivisorWeight (prime : ℕ) pair shifts := by
      apply Finset.prod_congr rfl
      intro pair hPair
      apply Finset.prod_congr rfl
      intro prime hPrime
      rw [(Finset.mem_filter.mp hPrime).2]

end Submission.SieveShiftedPairChoiceFiber
