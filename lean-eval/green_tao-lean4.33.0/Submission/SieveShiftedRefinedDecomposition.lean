import Submission.SieveShiftedRefinedPrimeProduct

namespace Submission.SieveShiftedRefinedDecomposition

open Submission.SieveLocalPrime
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedRefinedMajorant

noncomputable def shiftedPrimeGenericBaseline {terms : ℕ}
    (prime : ℕ) (assignment : Fin terms → ℕ × ℕ) : ℝ := by
  classical
  exact if (primeSelectedIndices prime assignment).card = 0 then 1
    else if (primeSelectedIndices prime assignment).card = 1 then (1 : ℝ) / prime
    else ((1 : ℝ) / prime) ^ 2

noncomputable def shiftedPrimeCollisionBonus {ambient terms : ℕ}
    (prime : ℕ) (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ := by
  classical
  exact if SelectedShiftCollisionAtPrime prime shifts assignment then
    (1 : ℝ) / prime
  else 0

lemma shiftedPrimeGenericBaseline_nonnegative {terms prime : ℕ}
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPrimeGenericBaseline prime assignment := by
  unfold shiftedPrimeGenericBaseline
  split_ifs <;> positivity

lemma shiftedPrimeCollisionBonus_nonnegative {ambient terms prime : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPrimeCollisionBonus prime shifts assignment := by
  unfold shiftedPrimeCollisionBonus
  split_ifs <;> positivity

theorem shiftedPrimeRefinedMajorant_le_generic_add_collision
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedPrimeRefinedMajorant prime shifts assignment ≤
      shiftedPrimeGenericBaseline prime assignment +
        shiftedPrimeCollisionBonus prime shifts assignment := by
  unfold shiftedPrimeRefinedMajorant shiftedPrimeGenericBaseline
    shiftedPrimeCollisionBonus
  by_cases hZero : (primeSelectedIndices prime assignment).card = 0
  · rw [if_pos hZero, if_pos hZero]
    by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
    · rw [if_pos hCollision]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg hCollision, add_zero]
  · rw [if_neg hZero, if_neg hZero]
    by_cases hOne : (primeSelectedIndices prime assignment).card = 1
    · rw [if_pos hOne, if_pos hOne]
      by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
      · rw [if_pos hCollision]
        exact le_add_of_nonneg_right (by positivity)
      · rw [if_neg hCollision, add_zero]
    · rw [if_neg hOne, if_neg hOne]
      by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
      · rw [if_pos hCollision, if_pos hCollision]
        exact le_add_of_nonneg_left (sq_nonneg ((1 : ℝ) / prime))
      · rw [if_neg hCollision, if_neg hCollision, add_zero]

theorem shiftedPrimeLocalInteractionBound_eq_generic_add_collision
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hTwo : 2 ≤ (primeSelectedIndices prime assignment).card) :
    shiftedPrimeLocalInteractionBound prime shifts assignment =
      2 * shiftedPrimeGenericBaseline prime assignment +
        2 * shiftedPrimeCollisionBonus prime shifts assignment := by
  unfold shiftedPrimeLocalInteractionBound shiftedPrimeGenericBaseline
    shiftedPrimeCollisionBonus
  rw [if_neg (by omega : (primeSelectedIndices prime assignment).card ≠ 0),
    if_neg (by omega : (primeSelectedIndices prime assignment).card ≠ 1)]
  by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
  · rw [if_pos hCollision, if_pos hCollision]
  · rw [if_neg hCollision, if_neg hCollision]
    ring

end Submission.SieveShiftedRefinedDecomposition
