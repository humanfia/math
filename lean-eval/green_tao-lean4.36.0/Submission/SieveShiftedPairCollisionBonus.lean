import Submission.SieveShiftedRefinedAssignmentSum
import Submission.SieveCollisionPairBound

open scoped BigOperators

namespace Submission.SieveShiftedPairCollisionBonus

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedRefinedDecomposition

noncomputable def shiftedPrimePairCollisionEnvelope
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∑ pair ∈ distinctFormPairs terms,
    if prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
      (1 : ℝ) / prime
    else 0

lemma shiftedPrimePairCollisionEnvelope_nonnegative
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedPrimePairCollisionEnvelope prime shifts := by
  unfold shiftedPrimePairCollisionEnvelope
  exact Finset.sum_nonneg fun pair hPair => by
    split_ifs <;> positivity

theorem shiftedPrimeCollisionBonus_le_pairCollisionEnvelope
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedPrimeCollisionBonus prime shifts assignment ≤
      shiftedPrimePairCollisionEnvelope prime shifts := by
  unfold shiftedPrimeCollisionBonus
  by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
  · rw [if_pos hCollision]
    obtain ⟨first, hFirst, second, hSecond, hNe, hCongruent⟩ := hCollision
    have hPair : (first, second) ∈ distinctFormPairs terms := by
      simp [distinctFormPairs, hNe]
    have hDvd : prime ∣
        shiftRepresentativeDifference (shifts first) (shifts second) := by
      unfold shiftRepresentativeDifference
      rw [prime_dvd_shiftRepresentativeDifference_iff]
      exact hCongruent
    calc
      (1 : ℝ) / prime =
          (if prime ∣ shiftRepresentativeDifference (shifts first) (shifts second) then
            (1 : ℝ) / prime else 0) := by rw [if_pos hDvd]
      _ ≤ shiftedPrimePairCollisionEnvelope prime shifts := by
        unfold shiftedPrimePairCollisionEnvelope
        exact Finset.single_le_sum (s := distinctFormPairs terms)
          (f := fun pair : Fin terms × Fin terms =>
            if prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
              (1 : ℝ) / prime else 0)
          (fun pair hPair => by split_ifs <;> positivity) (a := (first, second)) hPair
  · rw [if_neg hCollision]
    exact shiftedPrimePairCollisionEnvelope_nonnegative prime shifts

end Submission.SieveShiftedPairCollisionBonus
