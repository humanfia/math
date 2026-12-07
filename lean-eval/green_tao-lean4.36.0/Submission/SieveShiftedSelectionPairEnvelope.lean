import Submission.SieveShiftedPairCollisionBonus
import Submission.SieveShiftedSelectionLocal

open scoped BigOperators

namespace Submission.SieveShiftedSelectionPairEnvelope

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveSelectionPattern
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairCollisionBonus
open Submission.SieveShiftedSelectionLocal

noncomputable def shiftedPatternPrimeEnvelope
    {ambient terms : ℕ} (prime : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  2 * ((1 : ℝ) / prime) ^ 2 +
    2 * shiftedPrimePairCollisionEnvelope prime shifts

lemma shiftedPatternPrimeEnvelope_nonnegative
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient) :
    0 ≤ shiftedPatternPrimeEnvelope prime shifts := by
  unfold shiftedPatternPrimeEnvelope
  exact add_nonneg (by positivity)
    (mul_nonneg (by norm_num)
      (shiftedPrimePairCollisionEnvelope_nonnegative prime shifts))

theorem shiftedSelectedSetLocalInteractionBound_le_patternPrimeEnvelope
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (selected : Finset (Fin terms)) :
    shiftedSelectedSetLocalInteractionBound prime shifts selected ≤
      shiftedPatternPrimeEnvelope prime shifts := by
  unfold shiftedSelectedSetLocalInteractionBound shiftedPatternPrimeEnvelope
  by_cases hCollision : SelectedSetShiftCollisionAtPrime prime shifts selected
  · rw [if_pos hCollision]
    obtain ⟨first, hFirst, second, hSecond, hNe, hCongruent⟩ := hCollision
    have hPair : (first, second) ∈ distinctFormPairs terms := by
      simp [distinctFormPairs, hNe]
    have hDvd : prime ∣
        shiftRepresentativeDifference (shifts first) (shifts second) := by
      unfold shiftRepresentativeDifference
      rw [prime_dvd_shiftRepresentativeDifference_iff]
      exact hCongruent
    have hSingle : (1 : ℝ) / prime ≤
        shiftedPrimePairCollisionEnvelope prime shifts := by
      calc
        (1 : ℝ) / prime =
            (if prime ∣ shiftRepresentativeDifference
                (shifts first) (shifts second) then
              (1 : ℝ) / prime else 0) := by
          rw [if_pos hDvd]
        _ ≤ shiftedPrimePairCollisionEnvelope prime shifts := by
          unfold shiftedPrimePairCollisionEnvelope
          exact Finset.single_le_sum
            (s := distinctFormPairs terms)
            (f := fun pair : Fin terms × Fin terms =>
              if prime ∣ shiftRepresentativeDifference
                  (shifts pair.1) (shifts pair.2) then
                (1 : ℝ) / prime else 0)
            (fun pair hPair => by split_ifs <;> positivity)
            (a := (first, second)) hPair
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left hSingle (by norm_num : (0 : ℝ) ≤ 2)) _
  · rw [if_neg hCollision, add_zero]
    exact le_add_of_nonneg_right
      (mul_nonneg (by norm_num)
        (shiftedPrimePairCollisionEnvelope_nonnegative prime shifts))

theorem shifted_selectionPatternDifferenceProduct_abs_le_pairEnvelopeProduct
    {ambient terms wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) (subset : Finset ℕ)
    (hPrime : ∀ prime ∈ subset, prime.Prime)
    (hCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (pattern : PrimeSelectionPattern terms subset) :
    |selectionPatternDifferenceProduct wModulus residue
        (shiftedFamily shifts) subset pattern| ≤
      ∏ prime : {prime // prime ∈ subset},
        shiftedPatternPrimeEnvelope (prime : ℕ) shifts := by
  unfold selectionPatternDifferenceProduct
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀
  · intro prime hPrimeMember
    exact abs_nonneg _
  · intro prime hPrimeMember
    have hPrimeValue := hPrime prime prime.property
    have hPrimeW : ¬(prime : ℕ) ∣ wModulus :=
      (hPrimeValue.coprime_iff_not_dvd).mp
        (hCoprime prime prime.property).symm
    exact (shifted_selectedSetDensityDifference_abs_le_localInteractionBound
      hPrimeValue hPrimeW shifts (pattern prime)).trans
        (shiftedSelectedSetLocalInteractionBound_le_patternPrimeEnvelope
          shifts (pattern prime))

end Submission.SieveShiftedSelectionPairEnvelope
