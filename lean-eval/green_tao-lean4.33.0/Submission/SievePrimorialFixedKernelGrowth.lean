import Submission.SievePrimorialTransformEnvelope

open scoped Topology

namespace Submission.SievePrimorialFixedKernelGrowth

open Filter
open Submission.SieveAllocationPrimewiseBound
open Submission.SievePrimorialFactorGrowth
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveSelbergEulerProductBound

lemma eventually_const_le_natCast_rpow
    {constant exponent : ℝ} (hExponent : 0 < exponent) :
    ∀ᶠ cutoff : ℕ in atTop,
      constant ≤ (cutoff : ℝ) ^ exponent :=
  ((tendsto_rpow_atTop hExponent).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop constant

theorem eventually_normalizedAllocationFixedKernel_primorial_le_rpow
    {exponent : ℝ} (hExponent : 0 < exponent) :
    ∀ᶠ cutoff : ℕ in atTop,
      normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ≤
        (cutoff : ℝ) ^ exponent := by
  have hHalf : 0 < exponent / 2 := by linarith
  have hEighth : 0 < exponent / 8 := by linarith
  have hCoefficient : ∀ᶠ cutoff : ℕ in atTop,
      primorialAllocationKernelCoefficient ≤
        (cutoff : ℝ) ^ (exponent / 2) :=
    eventually_const_le_natCast_rpow hHalf
  have hRatio : ∀ᶠ cutoff : ℕ in atTop,
      primorialTotientRatio cutoff ≤
        (cutoff : ℝ) ^ (exponent / 8) := by
    simpa [primorialTotientRatio] using
      eventually_primorial_div_totient_le_rpow hEighth
  have hExceptional : ∀ᶠ cutoff : ℕ in atTop,
      reciprocalEulerExceptionalNorm (primorial cutoff) ≤
        (cutoff : ℝ) ^ (exponent / 8) :=
    eventually_reciprocalEulerExceptionalNorm_primorial_le_rpow hEighth
  filter_upwards [hCoefficient, hRatio, hExceptional,
      eventually_ge_atTop 1] with cutoff hCoefficient hRatio hExceptional hCutoff
  have hCutoffReal : (0 : ℝ) < cutoff := by exact_mod_cast hCutoff
  have hRatioPow : primorialTotientRatio cutoff ^ 3 ≤
      ((cutoff : ℝ) ^ (exponent / 8)) ^ 3 :=
    pow_le_pow_left₀ (primorialTotientRatio_nonnegative cutoff) hRatio 3
  rw [normalizedAllocationFixedKernel_primorial_eq]
  calc
    primorialAllocationKernelCoefficient *
          primorialTotientRatio cutoff ^ 3 *
          reciprocalEulerExceptionalNorm (primorial cutoff) ≤
        (cutoff : ℝ) ^ (exponent / 2) *
          ((cutoff : ℝ) ^ (exponent / 8)) ^ 3 *
          reciprocalEulerExceptionalNorm (primorial cutoff) := by
      apply mul_le_mul_of_nonneg_right _
        (reciprocalEulerExceptionalNorm_nonnegative (primorial cutoff))
      exact mul_le_mul hCoefficient hRatioPow
        (pow_nonneg (primorialTotientRatio_nonnegative cutoff) 3)
        (Real.rpow_nonneg hCutoffReal.le _)
    _ ≤ (cutoff : ℝ) ^ (exponent / 2) *
          ((cutoff : ℝ) ^ (exponent / 8)) ^ 3 *
          (cutoff : ℝ) ^ (exponent / 8) := by
      apply mul_le_mul_of_nonneg_left hExceptional
      positivity
    _ = (cutoff : ℝ) ^ exponent := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hCutoffReal.le]
      rw [← Real.rpow_add hCutoffReal, ← Real.rpow_add hCutoffReal]
      congr 1
      ring

end Submission.SievePrimorialFixedKernelGrowth
