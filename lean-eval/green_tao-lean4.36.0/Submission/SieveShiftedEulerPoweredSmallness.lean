import Submission.SieveShiftedEulerPairProduct
import Submission.SieveShiftedEulerZeroDecay

namespace Submission.SieveShiftedEulerPoweredSmallness

open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerZeroDecay
open Submission.SieveShiftedEulerZeroGrowth

lemma sieveExponent_mul_shiftedPairEulerPoweredZeroMomentExponent_lt_one_of_lt_complexity
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTermsComplexity : terms <
      sieveComplexity length hLength density hDensity hDensityUpper)
    (hMomentComplexity : moment <
      sieveComplexity length hLength density hDensity hDensityUpper) :
    sieveExponent length hLength density hDensity hDensityUpper *
        (shiftedPairEulerZeroMomentExponent terms
          (shiftedOrderedDistinctPairCount terms * moment) : ℕ) < 1 := by
  let complexity := sieveComplexity length hLength density hDensity hDensityUpper
  change terms < complexity at hTermsComplexity
  change moment < complexity at hMomentComplexity
  have hComplexityPositive : 0 < complexity := by
    exact sieveComplexity_pos length hLength density hDensity hDensityUpper
  have hPairCount : shiftedOrderedDistinctPairCount terms ≤ complexity ^ 2 :=
    (shiftedOrderedDistinctPairCount_le_square terms).trans
      (Nat.pow_le_pow_left hTermsComplexity.le 2)
  have hEffectiveMoment : shiftedOrderedDistinctPairCount terms * moment ≤
      complexity ^ 3 := by
    calc
      shiftedOrderedDistinctPairCount terms * moment ≤
          complexity ^ 2 * complexity :=
        Nat.mul_le_mul hPairCount hMomentComplexity.le
      _ = complexity ^ 3 := by ring
  have hPowerMonotone : 128 ^ terms ≤ 128 ^ complexity :=
    Nat.pow_le_pow_right (by norm_num) hTermsComplexity.le
  have hExponentUpper :
      shiftedPairEulerZeroMomentExponent terms
          (shiftedOrderedDistinctPairCount terms * moment) ≤
        4 * complexity ^ 4 * 128 ^ complexity := by
    unfold shiftedPairEulerZeroMomentExponent shiftedPairEulerZeroGrowthExponent
      normalizedAllocationLocalWeightNat
    calc
      (2 * terms) * (2 * 128 ^ terms) *
          (shiftedOrderedDistinctPairCount terms * moment) =
        4 * terms * (shiftedOrderedDistinctPairCount terms * moment) *
          128 ^ terms := by ring
      _ ≤ 4 * complexity * complexity ^ 3 * 128 ^ complexity := by
        gcongr
      _ = 4 * complexity ^ 4 * 128 ^ complexity := by ring
  have hCore : 4 * complexity ^ 4 < 100 * complexity ^ 5 := by
    have hFour : 4 < 100 * complexity := by omega
    have hFourthPositive : 0 < complexity ^ 4 :=
      pow_pos hComplexityPositive 4
    have hScaled := Nat.mul_lt_mul_of_pos_right hFour hFourthPositive
    calc
      4 * complexity ^ 4 < (100 * complexity) * complexity ^ 4 := hScaled
      _ = 100 * complexity ^ 5 := by ring
  have hDenominatorUpper : 4 * complexity ^ 4 * 128 ^ complexity <
      100 * complexity ^ 5 * 128 ^ complexity :=
    Nat.mul_lt_mul_of_pos_right hCore (pow_pos (by norm_num) _)
  have hExponentBound :
      shiftedPairEulerZeroMomentExponent terms
          (shiftedOrderedDistinctPairCount terms * moment) <
        100 * complexity ^ 5 * 128 ^ complexity :=
    hExponentUpper.trans_lt hDenominatorUpper
  have hDenominatorPositive : (0 : ℝ) <
      ((100 * complexity ^ 5 * 128 ^ complexity : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (by norm_num) (pow_pos hComplexityPositive 5))
      (pow_pos (by norm_num) _)
  unfold sieveExponent
  change (((100 * complexity ^ 5 * 128 ^ complexity : ℕ) : ℝ)⁻¹) *
      (shiftedPairEulerZeroMomentExponent terms
        (shiftedOrderedDistinctPairCount terms * moment) : ℕ) < 1
  rw [inv_mul_eq_div, div_lt_one hDenominatorPositive]
  exact_mod_cast hExponentBound

lemma sieveExponent_mul_shiftedPairEulerPoweredZeroMomentExponent_lt_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTerms : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMoment : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    sieveExponent length hLength density hDensity hDensityUpper *
        (shiftedPairEulerZeroMomentExponent terms
          (shiftedOrderedDistinctPairCount terms * moment) : ℕ) < 1 := by
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  have hTermsComplexity : terms <
      sieveComplexity length hLength density hDensity hDensityUpper := by
    change terms ≤ budget.correlationTermCount at hTerms
    change terms < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  have hMomentComplexity : moment <
      sieveComplexity length hLength density hDensity hDensityUpper := by
    change moment ≤ budget.momentOrder at hMoment
    change moment < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  exact
    sieveExponent_mul_shiftedPairEulerPoweredZeroMomentExponent_lt_one_of_lt_complexity
      length hLength density hDensity hDensityUpper hTermsComplexity hMomentComplexity

end Submission.SieveShiftedEulerPoweredSmallness
