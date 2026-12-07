import Submission.SieveShiftedPairEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedZModEnvelope

open Finset
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairAllocation
open Submission.SieveShiftedPairEnvelope

lemma shiftRepresentativeDifference_eq_sub_val
    {ambient : ℕ} (hAmbient : 0 < ambient) {first second : ZMod ambient}
    (hLe : second.val ≤ first.val) :
    shiftRepresentativeDifference first second = (first - second).val := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  rw [ZMod.val_sub hLe]
  unfold shiftRepresentativeDifference
  rw [show (first.val : ℤ) - second.val =
      -((second.val : ℤ) - first.val) by ring,
    Int.natAbs_neg, Int.natAbs_natCast_sub_natCast_of_le hLe]

lemma shiftRepresentativeDifference_eq_neg_sub_val
    {ambient : ℕ} (hAmbient : 0 < ambient) {first second : ZMod ambient}
    (hLe : first.val ≤ second.val) :
    shiftRepresentativeDifference first second = (-(first - second)).val := by
  letI : NeZero ambient := ⟨hAmbient.ne'⟩
  rw [show -(first - second) = second - first by abel, ZMod.val_sub hLe]
  unfold shiftRepresentativeDifference
  exact Int.natAbs_natCast_sub_natCast_of_le hLe

noncomputable def shiftedZModExceptionalEnvelope
    (level terms wModulus : ℕ) {ambient : ℕ} (difference : ZMod ambient) : ℝ :=
  shiftedPairExceptionalEnvelope level terms wModulus difference.val +
    shiftedPairExceptionalEnvelope level terms wModulus (-difference).val

lemma shiftedZModExceptionalEnvelope_nonnegative
    (level terms wModulus : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    0 ≤ shiftedZModExceptionalEnvelope level terms wModulus difference := by
  unfold shiftedZModExceptionalEnvelope
  exact add_nonneg
    (shiftedPairExceptionalEnvelope_nonnegative level terms wModulus difference.val)
    (shiftedPairExceptionalEnvelope_nonnegative level terms wModulus (-difference).val)

theorem shiftedPairExceptionalEnvelope_le_zmodEnvelope
    {ambient : ℕ} (hAmbient : 0 < ambient) (level terms wModulus : ℕ)
    (first second : ZMod ambient) :
    shiftedPairExceptionalEnvelope level terms wModulus
        (shiftRepresentativeDifference first second) ≤
      shiftedZModExceptionalEnvelope level terms wModulus (first - second) := by
  unfold shiftedZModExceptionalEnvelope
  by_cases hLe : second.val ≤ first.val
  · rw [shiftRepresentativeDifference_eq_sub_val hAmbient hLe]
    exact le_add_of_nonneg_right
      (shiftedPairExceptionalEnvelope_nonnegative level terms wModulus
        (-(first - second)).val)
  · have hReverse : first.val ≤ second.val := by omega
    rw [shiftRepresentativeDifference_eq_neg_sub_val hAmbient hReverse]
    exact le_add_of_nonneg_left
      (shiftedPairExceptionalEnvelope_nonnegative level terms wModulus
        (first - second).val)

theorem shiftedSignedPairExceptionalBound_le_zmodPairEnvelopes
    {ambient terms : ℕ} (hAmbient : 0 < ambient) (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSignedPairExceptionalBound level wModulus shifts ≤
      ∑ pair ∈ distinctFormPairs terms,
        shiftedZModExceptionalEnvelope level terms wModulus
          (shifts pair.1 - shifts pair.2) := by
  exact (shiftedSignedPairExceptionalBound_le_pairEnvelopes level wModulus shifts).trans
    (Finset.sum_le_sum fun pair hPair =>
      shiftedPairExceptionalEnvelope_le_zmodEnvelope hAmbient level terms wModulus
        (shifts pair.1) (shifts pair.2))

end Submission.SieveShiftedZModEnvelope
