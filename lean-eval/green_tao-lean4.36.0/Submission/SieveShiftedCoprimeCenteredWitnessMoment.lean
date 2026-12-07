import Submission.SieveShiftedCoprimeCenteredProduct
import Submission.SieveShiftedCoprimeCenteredZero

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeCenteredWitnessMoment

open Filter
open Submission.FiniteAverage
open Submission.RelativeSzemeredi
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveMajorant
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedCoprimeCenteredMoment
open Submission.SieveShiftedCoprimeCenteredProduct
open Submission.SieveShiftedCoprimeCenteredZero
open Submission.SieveShiftedCoprimeKernelMomentDecay
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerNonzeroMoment
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveSignedPrimeOuter

theorem eventually_eventually_zmodAverage_normalizedCoprimeShiftedCollisionWitness_pow_lt
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMomentPositive : 1 ≤ moment)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∀ᶠ cutoff : ℕ in atTop, ∀ᶠ ambient : ℕ in atTop,
      ∀ hAmbient : 0 < ambient,
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          normalizedCoprimeShiftedCollisionWitness cutoff
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              terms difference ^ moment) < tolerance := by
  let exponent := shiftedOrderedDistinctPairCount terms * moment
  let kernelPower := terms * moment
  let momentScale := (2 : ℝ) ^ moment * (2 : ℝ) ^ moment
  let small := tolerance / (2 * momentScale)
  have hMomentScalePositive : 0 < momentScale := by
    dsimp only [momentScale]
    positivity
  have hSmallPositive : 0 < small := by
    exact div_pos hTolerance (mul_pos (by norm_num) hMomentScalePositive)
  have hMainSmall :=
    eventually_normalizedKernel_pow_mul_coprimeMainProduct_sub_one_lt
      terms exponent kernelPower hSmallPositive
  filter_upwards [hMainSmall] with cutoff hMainSmall
  have hZeroTendsto :=
    tendsto_normalizedKernel_pow_mul_coprimeShiftedPairNaturalEuler_zero
      length hLength density hDensity hDensityUpper cutoff kernelPower
      hTermsBudget hMomentBudget
  have hZeroSmall : ∀ᶠ ambient : ℕ in atTop,
      normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ kernelPower *
        (shiftedPairNaturalEulerProduct terms
            (coprimeAssignmentPrimeRange cutoff
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              terms) 0 ^ exponent /
          ambient) < small :=
    (tendsto_order.mp hZeroTendsto).2 small hSmallPositive
  filter_upwards [hZeroSmall] with ambient hZeroSmall
  intro hAmbient
  let level := sieveLevel
    (sieveExponent length hLength density hDensity hDensityUpper) ambient
  let kernel := normalizedAllocationFixedKernel (primorial cutoff)
    (primorialTransformEnvelopeConstant cutoff)
  let zeroTerm := shiftedPairNaturalEulerProduct terms
      (coprimeAssignmentPrimeRange cutoff level terms) 0 ^ exponent /
    (ambient : ℝ)
  let mainExcess := shiftedPairEulerMomentMainProduct terms exponent
      (coprimeAssignmentPrimeRange cutoff level terms) - 1
  have hKernelPowerNonnegative : 0 ≤ kernel ^ kernelPower := by
    exact pow_nonneg (normalizedAllocationFixedKernel_nonnegative
      (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) _
  have hCenteredMoment :=
    zmodAverage_coprimeShiftedPairCenteredPoweredEnvelope_pow_le
      (terms := terms) hAmbient hMomentPositive cutoff level
  have hCenteredMoment' :
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          coprimeShiftedPairCenteredPoweredEnvelope
            cutoff level terms difference ^ moment) ≤
        (2 : ℝ) ^ moment * (zeroTerm + mainExcess) := by
    dsimp only [zeroTerm, mainExcess, exponent]
    simpa only [sub_eq_add_neg, add_assoc] using hCenteredMoment
  have hWitnessAverage :
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        normalizedCoprimeShiftedCollisionWitness cutoff level terms difference ^ moment) =
      (2 : ℝ) ^ moment * kernel ^ kernelPower *
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          coprimeShiftedPairCenteredPoweredEnvelope
            cutoff level terms difference ^ moment) := by
    unfold normalizedCoprimeShiftedCollisionWitness
    simp only [mul_pow]
    rw [zmodAverage_smul]
    dsimp only [kernel, kernelPower]
    rw [← pow_mul]
  have hSmallSum : small + small = tolerance / momentScale := by
    dsimp only [small]
    field_simp [hMomentScalePositive.ne']
    norm_num
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        normalizedCoprimeShiftedCollisionWitness cutoff level terms difference ^ moment) =
      (2 : ℝ) ^ moment * kernel ^ kernelPower *
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          coprimeShiftedPairCenteredPoweredEnvelope
            cutoff level terms difference ^ moment) := hWitnessAverage
    _ ≤ (2 : ℝ) ^ moment * kernel ^ kernelPower *
        ((2 : ℝ) ^ moment * (zeroTerm + mainExcess)) := by
      exact mul_le_mul_of_nonneg_left hCenteredMoment' <|
        mul_nonneg (pow_nonneg (by norm_num) _) hKernelPowerNonnegative
    _ = momentScale *
        (kernel ^ kernelPower * zeroTerm +
          kernel ^ kernelPower * mainExcess) := by
      dsimp only [momentScale]
      ring
    _ < momentScale * (small + small) := by
      apply mul_lt_mul_of_pos_left _ hMomentScalePositive
      exact add_lt_add hZeroSmall (hMainSmall level)
    _ = tolerance := by
      rw [hSmallSum]
      field_simp [hMomentScalePositive.ne']

end Submission.SieveShiftedCoprimeCenteredWitnessMoment
