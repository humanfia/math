import Submission.SievePrimorialFixedKernelGrowth
import Submission.SieveShiftedCoprimeMomentTailRate

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeKernelMomentDecay

open Filter Finset
open Submission.SieveAllocationPrimewiseBound
open Submission.SievePrimorialFixedKernelGrowth
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedCoprimeMomentTailRate
open Submission.SieveShiftedEulerMomentBound
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerNonzeroMoment

noncomputable def normalizedCollisionMomentTailBound
    (terms exponent kernelPower cutoff : ℕ) : ℝ :=
  normalizedAllocationFixedKernel (primorial cutoff)
      (primorialTransformEnvelopeConstant cutoff) ^ kernelPower *
    (2 * shiftedPairEulerMomentDecayConstant terms exponent *
      (cutoff : ℝ)⁻¹)

lemma normalizedCollisionMomentTailBound_nonnegative
    (terms exponent kernelPower cutoff : ℕ) :
    0 ≤ normalizedCollisionMomentTailBound
      terms exponent kernelPower cutoff := by
  unfold normalizedCollisionMomentTailBound
  exact mul_nonneg
    (pow_nonneg (normalizedAllocationFixedKernel_nonnegative
      (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) _)
    (mul_nonneg (mul_nonneg (by norm_num)
      (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent))
      (inv_nonneg.mpr (Nat.cast_nonneg cutoff)))

theorem eventually_normalizedCollisionMomentTailBound_le_rpow
    (terms exponent kernelPower : ℕ) :
    ∀ᶠ cutoff : ℕ in atTop,
      normalizedCollisionMomentTailBound
          terms exponent kernelPower cutoff ≤
        (2 * shiftedPairEulerMomentDecayConstant terms exponent) *
          (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let growthExponent : ℝ := 1 / (2 * ((kernelPower : ℝ) + 1))
  have hGrowthExponent : 0 < growthExponent := by
    dsimp [growthExponent]
    positivity
  have hKernel : ∀ᶠ cutoff : ℕ in atTop,
      normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ≤
        (cutoff : ℝ) ^ growthExponent :=
    eventually_normalizedAllocationFixedKernel_primorial_le_rpow
      hGrowthExponent
  filter_upwards [hKernel, eventually_ge_atTop 1] with
    cutoff hKernel hCutoff
  have hCutoffPositive : 0 < cutoff := by omega
  have hCutoffRealPositive : (0 : ℝ) < cutoff := by
    exact_mod_cast hCutoffPositive
  have hCutoffRealOne : (1 : ℝ) ≤ cutoff := by exact_mod_cast hCutoff
  have hKernelPow :
      normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ kernelPower ≤
        ((cutoff : ℝ) ^ growthExponent) ^ kernelPower :=
    pow_le_pow_left₀
      (normalizedAllocationFixedKernel_nonnegative
        (primorial cutoff) (primorialTransformEnvelopeConstant cutoff))
      hKernel kernelPower
  have hExponentHalf : growthExponent * (kernelPower : ℝ) ≤ 1 / 2 := by
    have hDenominator : 0 < 2 * ((kernelPower : ℝ) + 1) := by positivity
    dsimp [growthExponent]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDenominator).2
    nlinarith [show (0 : ℝ) ≤ kernelPower by positivity]
  have hKernelPowHalf : ((cutoff : ℝ) ^ growthExponent) ^ kernelPower ≤
      (cutoff : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCutoffRealPositive.le]
    exact Real.rpow_le_rpow_of_exponent_le hCutoffRealOne hExponentHalf
  unfold normalizedCollisionMomentTailBound
  calc
    normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ kernelPower *
        (2 * shiftedPairEulerMomentDecayConstant terms exponent *
          (cutoff : ℝ)⁻¹) ≤
      ((cutoff : ℝ) ^ growthExponent) ^ kernelPower *
        (2 * shiftedPairEulerMomentDecayConstant terms exponent *
          (cutoff : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_right hKernelPow
      exact mul_nonneg (mul_nonneg (by norm_num)
        (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent))
        (inv_nonneg.mpr hCutoffRealPositive.le)
    _ ≤ (cutoff : ℝ) ^ (1 / 2 : ℝ) *
        (2 * shiftedPairEulerMomentDecayConstant terms exponent *
          (cutoff : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_right hKernelPowHalf
      exact mul_nonneg (mul_nonneg (by norm_num)
        (shiftedPairEulerMomentDecayConstant_nonnegative terms exponent))
        (inv_nonneg.mpr hCutoffRealPositive.le)
    _ = (2 * shiftedPairEulerMomentDecayConstant terms exponent) *
        (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc
        (cutoff : ℝ) ^ (1 / 2 : ℝ) *
              (2 * shiftedPairEulerMomentDecayConstant terms exponent *
                (cutoff : ℝ)⁻¹) =
            (2 * shiftedPairEulerMomentDecayConstant terms exponent) *
              ((cutoff : ℝ) ^ (1 / 2 : ℝ) * (cutoff : ℝ)⁻¹) := by ring
        _ = (2 * shiftedPairEulerMomentDecayConstant terms exponent) *
              ((cutoff : ℝ) ^ (1 / 2 : ℝ) *
                (cutoff : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]
        _ = (2 * shiftedPairEulerMomentDecayConstant terms exponent) *
              (cutoff : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hCutoffRealPositive]
            congr 1
            ring_nf

theorem tendsto_normalizedCollisionMomentTailBound_zero
    (terms exponent kernelPower : ℕ) :
    Tendsto (normalizedCollisionMomentTailBound
      terms exponent kernelPower) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall
      (normalizedCollisionMomentTailBound_nonnegative
        terms exponent kernelPower)
  · filter_upwards
      [eventually_normalizedCollisionMomentTailBound_le_rpow
        terms exponent kernelPower] with cutoff hCutoff
    exact hCutoff
  · simpa using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
        tendsto_natCast_atTop_atTop).const_mul
          (2 * shiftedPairEulerMomentDecayConstant terms exponent)

lemma one_le_shiftedPairEulerMomentMainProduct
    (terms exponent : ℕ) (support : Finset ℕ) :
    1 ≤ shiftedPairEulerMomentMainProduct terms exponent support := by
  unfold shiftedPairEulerMomentMainProduct
  exact Finset.one_le_prod₀ fun prime hPrime =>
    le_add_of_nonneg_right <| div_nonneg
      (shiftedPairEulerLocalMomentExcess_nonnegative terms exponent prime)
      (Nat.cast_nonneg prime)

theorem eventually_normalizedKernel_pow_mul_coprimeMainProduct_sub_one_lt
    (terms exponent kernelPower : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop,
      ∀ level : ℕ,
        normalizedAllocationFixedKernel (primorial cutoff)
              (primorialTransformEnvelopeConstant cutoff) ^ kernelPower *
            (shiftedPairEulerMomentMainProduct terms exponent
              (coprimeAssignmentPrimeRange cutoff level terms) - 1) <
          tolerance := by
  have hSmall : ∀ᶠ cutoff : ℕ in atTop,
      normalizedCollisionMomentTailBound
        terms exponent kernelPower cutoff < tolerance :=
    (tendsto_order.mp
      (tendsto_normalizedCollisionMomentTailBound_zero
        terms exponent kernelPower)).2 tolerance hTolerance
  have hConstant : ∀ᶠ cutoff : ℕ in atTop,
      shiftedPairEulerMomentDecayConstant terms exponent ≤ (cutoff : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (shiftedPairEulerMomentDecayConstant terms exponent)
  filter_upwards [hSmall, hConstant, eventually_ge_atTop 1] with
    cutoff hSmall hConstant hCutoff
  intro level
  have hMain := shiftedPairEulerMomentMainProduct_coprime_sub_one_le_inv
    level terms exponent (by omega : 0 < cutoff) hConstant
  have hKernelNonnegative :
      0 ≤ normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ kernelPower :=
    pow_nonneg (normalizedAllocationFixedKernel_nonnegative
      (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) _
  calc
    normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ kernelPower *
          (shiftedPairEulerMomentMainProduct terms exponent
            (coprimeAssignmentPrimeRange cutoff level terms) - 1) ≤
        normalizedCollisionMomentTailBound
          terms exponent kernelPower cutoff := by
      exact mul_le_mul_of_nonneg_left hMain hKernelNonnegative
    _ < tolerance := hSmall

end Submission.SieveShiftedCoprimeKernelMomentDecay
