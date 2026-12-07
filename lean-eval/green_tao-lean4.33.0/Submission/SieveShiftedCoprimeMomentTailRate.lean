import Submission.SieveAllocationEulerTailRate
import Submission.SieveShiftedCoprimeMomentTail

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeMomentTailRate

open Submission.SieveAllocationEulerTailRate
open Submission.SieveShiftedCoprimeMomentTail
open Submission.SieveShiftedEulerMomentBound

theorem shiftedPairMomentReciprocalSquareTail_le_inv
    (terms exponent : ℕ) {cutoff : ℕ} (hCutoff : 0 < cutoff) :
    shiftedPairMomentReciprocalSquareTail terms exponent cutoff ≤
      shiftedPairEulerMomentDecayConstant terms exponent * (cutoff : ℝ)⁻¹ := by
  rw [shiftedPairMomentReciprocalSquareTail, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (raw_reciprocalSquareTail_le_inv hCutoff)
    (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent)

theorem exp_shiftedPairMomentReciprocalSquareTail_sub_one_le
    (terms exponent : ℕ) {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hConstantCutoff :
      shiftedPairEulerMomentDecayConstant terms exponent ≤ cutoff) :
    Real.exp (shiftedPairMomentReciprocalSquareTail
        terms exponent cutoff) - 1 ≤
      2 * shiftedPairEulerMomentDecayConstant terms exponent *
        (cutoff : ℝ)⁻¹ := by
  have hTailRate := shiftedPairMomentReciprocalSquareTail_le_inv
    terms exponent hCutoff
  have hCutoffReal : (0 : ℝ) < cutoff := Nat.cast_pos.mpr hCutoff
  have hTailOne :
      shiftedPairMomentReciprocalSquareTail terms exponent cutoff ≤ 1 := by
    calc
      shiftedPairMomentReciprocalSquareTail terms exponent cutoff ≤
          shiftedPairEulerMomentDecayConstant terms exponent *
            (cutoff : ℝ)⁻¹ := hTailRate
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hCutoffReal]
        simpa using hConstantCutoff
  calc
    Real.exp (shiftedPairMomentReciprocalSquareTail
          terms exponent cutoff) - 1 ≤
        2 * shiftedPairMomentReciprocalSquareTail
          terms exponent cutoff :=
      exp_sub_one_le_two_mul_of_nonnegative_of_le_one
        (shiftedPairMomentReciprocalSquareTail_nonnegative
          terms exponent cutoff) hTailOne
    _ ≤ 2 * (shiftedPairEulerMomentDecayConstant terms exponent *
          (cutoff : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hTailRate (by norm_num)
    _ = 2 * shiftedPairEulerMomentDecayConstant terms exponent *
        (cutoff : ℝ)⁻¹ := by ring

theorem shiftedPairEulerMomentMainProduct_coprime_sub_one_le_inv
    (level terms exponent : ℕ) {cutoff : ℕ} (hCutoff : 0 < cutoff)
    (hConstantCutoff :
      shiftedPairEulerMomentDecayConstant terms exponent ≤ cutoff) :
    Submission.SieveShiftedEulerNonzeroMoment.shiftedPairEulerMomentMainProduct
          terms exponent
            (Submission.SieveShiftedCoprimeCenteredEnvelope.coprimeAssignmentPrimeRange
              cutoff level terms) - 1 ≤
      2 * shiftedPairEulerMomentDecayConstant terms exponent *
        (cutoff : ℝ)⁻¹ := by
  exact (shiftedPairEulerMomentMainProduct_coprime_sub_one_le_exp_tail_sub_one
    level terms exponent cutoff).trans
      (exp_shiftedPairMomentReciprocalSquareTail_sub_one_le
        terms exponent hCutoff hConstantCutoff)

end Submission.SieveShiftedCoprimeMomentTailRate
