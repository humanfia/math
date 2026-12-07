import Submission.SieveShiftedCoprimeEulerSeparation
import Submission.SieveShiftedEulerPairProduct

noncomputable section

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeCenteredEnvelope

open Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveShiftedCoprimeEulerSeparation
open Submission.SieveShiftedEulerEvenEnvelope
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedZModEnvelope
open Submission.SieveSignedPrimeOuter

def coprimeAssignmentPrimeRange (cutoff level terms : ℕ) : Finset ℕ :=
  (assignmentPrimeRange level terms).filter fun prime =>
    (primorial cutoff).Coprime prime

lemma mem_coprimeAssignmentPrimeRange
    {cutoff level terms prime : ℕ} :
    prime ∈ coprimeAssignmentPrimeRange cutoff level terms ↔
      prime ∈ assignmentPrimeRange level terms ∧
        (primorial cutoff).Coprime prime := by
  simp [coprimeAssignmentPrimeRange]

lemma one_le_shiftedPairNaturalEulerProduct
    (terms : ℕ) (support : Finset ℕ) (value : ℕ) :
    1 ≤ shiftedPairNaturalEulerProduct terms support value := by
  unfold shiftedPairNaturalEulerProduct
  exact Finset.one_le_prod₀ fun prime hPrime =>
    le_add_of_nonneg_right <| mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms)
      (by split_ifs <;> positivity)

theorem coprimeShiftedPairCollisionEulerProduct_eq_natural
    {ambient : ℕ} (cutoff level terms : ℕ)
    (first second : ZMod ambient) :
    coprimeShiftedPairCollisionEulerProduct
        (primorial cutoff) level terms first second =
      shiftedPairNaturalEulerProduct terms
        (coprimeAssignmentPrimeRange cutoff level terms)
        (shiftRepresentativeDifference first second) := by
  unfold coprimeShiftedPairCollisionEulerProduct
    shiftedPairNaturalEulerProduct coprimeAssignmentPrimeRange
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro prime hPrime
  by_cases hCoprime : (primorial cutoff).Coprime prime
  · rw [if_pos hCoprime, coprimeShiftedPairCollisionPrimeWeight,
      if_pos hCoprime]
  · rw [if_neg hCoprime, coprimeShiftedPairCollisionPrimeWeight,
      if_neg hCoprime, add_zero]

noncomputable def coprimeShiftedPairCenteredPoweredEnvelope
    (cutoff level terms : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  let support := coprimeAssignmentPrimeRange cutoff level terms
  let exponent := shiftedOrderedDistinctPairCount terms
  (shiftedPairNaturalEulerProduct terms support difference.val ^ exponent - 1) +
    (shiftedPairNaturalEulerProduct terms support (-difference).val ^ exponent - 1)

lemma coprimeShiftedPairCenteredPoweredEnvelope_nonnegative
    (cutoff level terms : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ coprimeShiftedPairCenteredPoweredEnvelope
      cutoff level terms difference := by
  unfold coprimeShiftedPairCenteredPoweredEnvelope
  exact add_nonneg
    (sub_nonneg.mpr <| one_le_pow₀ <|
      one_le_shiftedPairNaturalEulerProduct terms _ difference.val)
    (sub_nonneg.mpr <| one_le_pow₀ <|
      one_le_shiftedPairNaturalEulerProduct terms _ (-difference).val)

lemma coprimeShiftedPairCenteredPoweredEnvelope_neg
    (cutoff level terms : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    coprimeShiftedPairCenteredPoweredEnvelope
        cutoff level terms (-difference) =
      coprimeShiftedPairCenteredPoweredEnvelope
        cutoff level terms difference := by
  unfold coprimeShiftedPairCenteredPoweredEnvelope
  rw [neg_neg, add_comm]

theorem coprimeShiftedPairCollisionEulerProduct_pow_sub_one_le_centered
    {ambient : ℕ} (hAmbient : 0 < ambient)
    (cutoff level terms : ℕ) (first second : ZMod ambient) :
    coprimeShiftedPairCollisionEulerProduct
          (primorial cutoff) level terms first second ^
        shiftedOrderedDistinctPairCount terms - 1 ≤
      coprimeShiftedPairCenteredPoweredEnvelope
        cutoff level terms (first - second) := by
  rw [coprimeShiftedPairCollisionEulerProduct_eq_natural]
  unfold coprimeShiftedPairCenteredPoweredEnvelope
  by_cases hLe : second.val ≤ first.val
  · rw [shiftRepresentativeDifference_eq_sub_val hAmbient hLe]
    exact le_add_of_nonneg_right <| sub_nonneg.mpr <| one_le_pow₀ <|
      one_le_shiftedPairNaturalEulerProduct terms _ (-(first - second)).val
  · have hReverse : first.val ≤ second.val := by omega
    rw [shiftRepresentativeDifference_eq_neg_sub_val hAmbient hReverse]
    exact le_add_of_nonneg_left <| sub_nonneg.mpr <| one_le_pow₀ <|
      one_le_shiftedPairNaturalEulerProduct terms _ (first - second).val

end Submission.SieveShiftedCoprimeCenteredEnvelope
