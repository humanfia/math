import Submission.SieveShiftedEulerZModMoment
import Submission.SieveShiftedPairCorrelation

open scoped BigOperators

namespace Submission.SieveShiftedEulerEvenEnvelope

open Finset
open Submission.Pseudorandom
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedEulerZModMoment
open Submission.SieveShiftedPairAllocation
open Submission.SieveShiftedPairCorrelation
open Submission.SieveShiftedZModEnvelope

noncomputable def shiftedPairEvenNaturalEulerEnvelope
    (terms : ℕ) (support : Finset ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  shiftedPairNaturalEulerProduct terms support difference.val +
    shiftedPairNaturalEulerProduct terms support (-difference).val

lemma shiftedPairEvenNaturalEulerEnvelope_nonnegative
    (terms : ℕ) (support : Finset ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ shiftedPairEvenNaturalEulerEnvelope terms support difference := by
  unfold shiftedPairEvenNaturalEulerEnvelope
  exact add_nonneg
    (shiftedPairNaturalEulerProduct_nonnegative terms support difference.val)
    (shiftedPairNaturalEulerProduct_nonnegative terms support (-difference).val)

lemma shiftedPairEvenNaturalEulerEnvelope_neg
    (terms : ℕ) (support : Finset ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    shiftedPairEvenNaturalEulerEnvelope terms support (-difference) =
      shiftedPairEvenNaturalEulerEnvelope terms support difference := by
  unfold shiftedPairEvenNaturalEulerEnvelope
  rw [neg_neg, add_comm]

@[simp] lemma shiftedPairEvenNaturalEulerEnvelope_zero
    (terms : ℕ) (support : Finset ℕ) {ambient : ℕ} :
    shiftedPairEvenNaturalEulerEnvelope terms support (0 : ZMod ambient) =
      2 * shiftedPairNaturalEulerProduct terms support 0 := by
  unfold shiftedPairEvenNaturalEulerEnvelope
  simp
  ring

theorem shiftedPairNaturalEulerProduct_representative_le_evenEnvelope
    {ambient : ℕ} (hAmbient : 0 < ambient) (terms : ℕ) (support : Finset ℕ)
    (first second : ZMod ambient) :
    shiftedPairNaturalEulerProduct terms support
        (Submission.SieveShiftedFamilyLocal.shiftRepresentativeDifference first second) ≤
      shiftedPairEvenNaturalEulerEnvelope terms support (first - second) := by
  unfold shiftedPairEvenNaturalEulerEnvelope
  by_cases hLe : second.val ≤ first.val
  · rw [shiftRepresentativeDifference_eq_sub_val hAmbient hLe]
    exact le_add_of_nonneg_right
      (shiftedPairNaturalEulerProduct_nonnegative terms support
        (-(first - second)).val)
  · have hReverse : first.val ≤ second.val := by omega
    rw [shiftRepresentativeDifference_eq_neg_sub_val hAmbient hReverse]
    exact le_add_of_nonneg_left
      (shiftedPairNaturalEulerProduct_nonnegative terms support
        (first - second).val)

theorem shiftedPairCollisionEulerProduct_le_evenEnvelope
    {ambient : ℕ} (hAmbient : 0 < ambient) (level terms : ℕ)
    (first second : ZMod ambient) :
    shiftedPairCollisionEulerProduct level terms first second ≤
      shiftedPairEvenNaturalEulerEnvelope terms
        (Submission.SieveSignedPrimeOuter.assignmentPrimeRange level terms)
        (first - second) := by
  rw [shiftedPairCollisionEulerProduct_eq_natural]
  exact shiftedPairNaturalEulerProduct_representative_le_evenEnvelope
    hAmbient terms _ first second

theorem orderedDistinctPairEvenEulerEnvelopeSum_eq_pairCorrelationSum
    {ambient terms : ℕ} (support : Finset ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∑ pair ∈ distinctFormPairs terms,
        shiftedPairEvenNaturalEulerEnvelope terms support
          (shifts pair.1 - shifts pair.2)) =
      2 * PairCorrelationSum
        (shiftedPairEvenNaturalEulerEnvelope terms support) shifts := by
  exact orderedDistinctPairSum_eq_two_mul_pairCorrelationSum
    (shiftedPairEvenNaturalEulerEnvelope terms support)
    (shiftedPairEvenNaturalEulerEnvelope_neg terms support) shifts

end Submission.SieveShiftedEulerEvenEnvelope
