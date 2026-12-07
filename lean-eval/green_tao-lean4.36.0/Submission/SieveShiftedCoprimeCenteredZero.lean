import Submission.SieveShiftedCoprimeCenteredMoment
import Submission.SieveShiftedEulerPoweredMoment

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeCenteredZero

open Filter Finset
open Submission.RelativeSzemeredi
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveMajorant
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerPoweredSmallness
open Submission.SieveShiftedEulerZeroDecay
open Submission.SieveSignedPrimeOuter

lemma shiftedPairNaturalEulerProduct_mono_support
    (terms value : ℕ) {smaller larger : Finset ℕ}
    (hSubset : smaller ⊆ larger) :
    shiftedPairNaturalEulerProduct terms smaller value ≤
      shiftedPairNaturalEulerProduct terms larger value := by
  unfold shiftedPairNaturalEulerProduct
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hSubset
  · intro prime hPrime
    exact add_nonneg (by norm_num) <| mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms)
      (by split_ifs <;> positivity)
  · intro prime hPrime hNotSmaller
    exact le_add_of_nonneg_right <| mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms)
      (by split_ifs <;> positivity)

theorem tendsto_coprimeShiftedPairNaturalEuler_zero_pow_div_ambient
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) {terms moment : ℕ}
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    Tendsto (fun ambient : ℕ =>
      shiftedPairNaturalEulerProduct terms
          (coprimeAssignmentPrimeRange cutoff
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            terms) 0 ^
          (shiftedOrderedDistinctPairCount terms * moment) /
        ambient) atTop (𝓝 0) := by
  let exponent := sieveExponent length hLength density hDensity hDensityUpper
  let level := fun ambient : ℕ => sieveLevel exponent ambient
  let power := shiftedOrderedDistinctPairCount terms * moment
  have hSmall :=
    sieveExponent_mul_shiftedPairEulerPoweredZeroMomentExponent_lt_one
      length hLength density hDensity hDensityUpper hTermsBudget hMomentBudget
  have hUnfiltered : Tendsto (fun ambient : ℕ =>
      shiftedPairNaturalEulerProduct terms
          (assignmentPrimeRange (level ambient) terms) 0 ^ power /
        ambient) atTop (𝓝 0) := by
    exact tendsto_shiftedPairEuler_zeroMoment_div_ambient terms power
      (sieveExponent_pos length hLength density hDensity hDensityUpper) hSmall
  apply squeeze_zero'
  · exact Eventually.of_forall fun ambient => div_nonneg
      (pow_nonneg (shiftedPairNaturalEulerProduct_nonnegative terms _ 0) _)
      (Nat.cast_nonneg ambient)
  · exact Eventually.of_forall fun ambient =>
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀
          (shiftedPairNaturalEulerProduct_nonnegative terms _ 0)
          (shiftedPairNaturalEulerProduct_mono_support terms 0 <| by
            intro prime hPrime
            exact (mem_coprimeAssignmentPrimeRange.mp hPrime).1)
          power)
        (Nat.cast_nonneg ambient)
  · exact hUnfiltered

theorem tendsto_normalizedKernel_pow_mul_coprimeShiftedPairNaturalEuler_zero
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff kernelPower : ℕ) {terms moment : ℕ}
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    Tendsto (fun ambient : ℕ =>
      normalizedAllocationFixedKernel (primorial cutoff)
            (primorialTransformEnvelopeConstant cutoff) ^ kernelPower *
        (shiftedPairNaturalEulerProduct terms
            (coprimeAssignmentPrimeRange cutoff
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              terms) 0 ^
            (shiftedOrderedDistinctPairCount terms * moment) /
          ambient)) atTop (𝓝 0) := by
  simpa using
    (tendsto_coprimeShiftedPairNaturalEuler_zero_pow_div_ambient
      length hLength density hDensity hDensityUpper cutoff
      hTermsBudget hMomentBudget).const_mul
        (normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ kernelPower)

end Submission.SieveShiftedCoprimeCenteredZero
