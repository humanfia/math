import Submission.SieveShiftedPairChoiceExpansion

open scoped BigOperators

namespace Submission.SieveShiftedSqrtPairEnvelope

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedRefinedDecomposition

noncomputable def shiftedPrimeCollisionSqrtDecay (prime : ℕ) : ℝ :=
  (Real.sqrt prime)⁻¹

noncomputable def shiftedPrimeSqrtPairCollisionEnvelope
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∑ pair ∈ distinctFormPairs terms,
    if prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
      shiftedPrimeCollisionSqrtDecay prime
    else 0

lemma shiftedPrimeCollisionSqrtDecay_nonnegative (prime : ℕ) :
    0 ≤ shiftedPrimeCollisionSqrtDecay prime := by
  unfold shiftedPrimeCollisionSqrtDecay
  positivity

lemma shiftedPrimeSqrtPairCollisionEnvelope_nonnegative
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedPrimeSqrtPairCollisionEnvelope prime shifts := by
  unfold shiftedPrimeSqrtPairCollisionEnvelope
  exact Finset.sum_nonneg fun pair hPair => by
    split_ifs
    · exact shiftedPrimeCollisionSqrtDecay_nonnegative prime
    · exact le_rfl

lemma shiftedPrimeCollisionSqrtDecay_sq
    {prime : ℕ} (hPrime : prime.Prime) :
    shiftedPrimeCollisionSqrtDecay prime * shiftedPrimeCollisionSqrtDecay prime =
      (1 : ℝ) / prime := by
  have hPrimeReal : (0 : ℝ) < prime := by exact_mod_cast hPrime.pos
  have hSqrt : 0 < Real.sqrt prime := Real.sqrt_pos.2 hPrimeReal
  have hSq : Real.sqrt (prime : ℝ) ^ 2 = prime := Real.sq_sqrt hPrimeReal.le
  unfold shiftedPrimeCollisionSqrtDecay
  field_simp
  nlinarith

theorem shiftedPrimeCollisionBonus_le_sqrtDecay_mul_pairEnvelope
    {ambient terms prime : ℕ} (hPrime : prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedPrimeCollisionBonus prime shifts assignment ≤
      shiftedPrimeCollisionSqrtDecay prime *
        shiftedPrimeSqrtPairCollisionEnvelope prime shifts := by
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
    have hSingle : shiftedPrimeCollisionSqrtDecay prime ≤
        shiftedPrimeSqrtPairCollisionEnvelope prime shifts := by
      calc
        shiftedPrimeCollisionSqrtDecay prime =
            (if prime ∣ shiftRepresentativeDifference (shifts first) (shifts second) then
              shiftedPrimeCollisionSqrtDecay prime else 0) := by rw [if_pos hDvd]
        _ ≤ shiftedPrimeSqrtPairCollisionEnvelope prime shifts := by
          unfold shiftedPrimeSqrtPairCollisionEnvelope
          exact Finset.single_le_sum (s := distinctFormPairs terms)
            (f := fun pair : Fin terms × Fin terms =>
              if prime ∣ shiftRepresentativeDifference (shifts pair.1) (shifts pair.2) then
                shiftedPrimeCollisionSqrtDecay prime else 0)
            (fun pair hPair => by
              split_ifs
              · exact shiftedPrimeCollisionSqrtDecay_nonnegative prime
              · exact le_rfl)
            (a := (first, second)) hPair
    calc
      (1 : ℝ) / prime =
          shiftedPrimeCollisionSqrtDecay prime *
            shiftedPrimeCollisionSqrtDecay prime := by
        rw [shiftedPrimeCollisionSqrtDecay_sq hPrime]
      _ ≤ shiftedPrimeCollisionSqrtDecay prime *
          shiftedPrimeSqrtPairCollisionEnvelope prime shifts :=
        mul_le_mul_of_nonneg_left hSingle
          (shiftedPrimeCollisionSqrtDecay_nonnegative prime)
  · rw [if_neg hCollision]
    exact mul_nonneg (shiftedPrimeCollisionSqrtDecay_nonnegative prime)
      (shiftedPrimeSqrtPairCollisionEnvelope_nonnegative prime shifts)

end Submission.SieveShiftedSqrtPairEnvelope
