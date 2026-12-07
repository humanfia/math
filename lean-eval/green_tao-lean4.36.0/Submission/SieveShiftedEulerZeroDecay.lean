import Submission.SievePrimorialLatticeDiagonal
import Submission.SieveShiftedEulerZeroGrowth

noncomputable section

open scoped BigOperators Topology

namespace Submission.SieveShiftedEulerZeroDecay

open Filter Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.Pseudorandom
open Submission.RelativeSzemeredi
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerZeroGrowth
open Submission.SieveSignedPrimeOuter

noncomputable def shiftedPairEulerZeroMomentConstant
    (terms moment : ℕ) : ℝ :=
  Real.exp (normalizedAllocationLocalWeightConstant terms) ^ moment

def shiftedPairEulerZeroMomentExponent
    (terms moment : ℕ) : ℕ :=
  shiftedPairEulerZeroGrowthExponent terms * moment

lemma shiftedPairEulerZeroMomentConstant_nonnegative
    (terms moment : ℕ) :
    0 ≤ shiftedPairEulerZeroMomentConstant terms moment := by
  unfold shiftedPairEulerZeroMomentConstant
  positivity

lemma sieveExponent_mul_shiftedPairEulerZeroMomentExponent_lt_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms moment : ℕ}
    (hTerms : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount)
    (hMoment : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    sieveExponent length hLength density hDensity hDensityUpper *
        (shiftedPairEulerZeroMomentExponent terms moment : ℕ) < 1 := by
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  let complexity := sieveComplexity length hLength density hDensity hDensityUpper
  have hTermsComplexity : terms < complexity := by
    change terms ≤ budget.correlationTermCount at hTerms
    change terms < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  have hMomentComplexity : moment < complexity := by
    change moment ≤ budget.momentOrder at hMoment
    change moment < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  have hComplexityPositive : 0 < complexity := by
    exact sieveComplexity_pos length hLength density hDensity hDensityUpper
  have hPowerMonotone : 128 ^ terms ≤ 128 ^ complexity :=
    Nat.pow_le_pow_right (by norm_num) hTermsComplexity.le
  have hExponentUpper : shiftedPairEulerZeroMomentExponent terms moment ≤
      4 * complexity * complexity * 128 ^ complexity := by
    unfold shiftedPairEulerZeroMomentExponent shiftedPairEulerZeroGrowthExponent
      normalizedAllocationLocalWeightNat
    calc
      (2 * terms) * (2 * 128 ^ terms) * moment =
          4 * terms * moment * 128 ^ terms := by ring
      _ ≤ 4 * complexity * complexity * 128 ^ complexity := by
        gcongr
  have hCoreCubic : 4 * complexity * complexity < 100 * complexity ^ 3 := by
    have hFour : 4 < 100 * complexity := by omega
    have hSquarePositive : 0 < complexity * complexity :=
      Nat.mul_pos hComplexityPositive hComplexityPositive
    have hScaled := Nat.mul_lt_mul_of_pos_right hFour hSquarePositive
    calc
      4 * complexity * complexity = 4 * (complexity * complexity) := by ring
      _ < (100 * complexity) * (complexity * complexity) := hScaled
      _ = 100 * complexity ^ 3 := by ring
  have hCubicFifth : complexity ^ 3 ≤ complexity ^ 5 :=
    Nat.pow_le_pow_right hComplexityPositive (by omega)
  have hCore : 4 * complexity * complexity < 100 * complexity ^ 5 :=
    hCoreCubic.trans_le (Nat.mul_le_mul_left 100 hCubicFifth)
  have hDenominatorUpper : 4 * complexity * complexity * 128 ^ complexity <
      100 * complexity ^ 5 * 128 ^ complexity :=
    Nat.mul_lt_mul_of_pos_right hCore (pow_pos (by norm_num) _)
  have hExponentBound : shiftedPairEulerZeroMomentExponent terms moment <
      100 * complexity ^ 5 * 128 ^ complexity :=
    hExponentUpper.trans_lt hDenominatorUpper
  have hDenominatorPositive : (0 : ℝ) <
      ((100 * complexity ^ 5 * 128 ^ complexity : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (by norm_num) (pow_pos hComplexityPositive 5))
      (pow_pos (by norm_num) _)
  unfold sieveExponent
  change (((100 * complexity ^ 5 * 128 ^ complexity : ℕ) : ℝ)⁻¹) *
      (shiftedPairEulerZeroMomentExponent terms moment : ℕ) < 1
  rw [inv_mul_eq_div, div_lt_one hDenominatorPositive]
  exact_mod_cast hExponentBound

theorem tendsto_constant_mul_sieveLevel_pow_div_zero
    (constant : ℝ) (hConstant : 0 ≤ constant) (power : ℕ)
    {exponent : ℝ} (hSmall : exponent * (power : ℕ) < 1) :
    Tendsto (fun ambient : ℕ =>
      constant * (sieveLevel exponent ambient : ℝ) ^ power / ambient)
      atTop (𝓝 0) := by
  let gap : ℝ := 1 - exponent * (power : ℕ)
  have hGap : 0 < gap := by
    dsimp only [gap]
    linarith
  have hUpper : ∀ᶠ ambient : ℕ in atTop,
      constant * (sieveLevel exponent ambient : ℝ) ^ power / ambient ≤
        constant * (ambient : ℝ) ^ (-gap) := by
    filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    have hAmbientPositive : (0 : ℝ) < ambient := by
      exact_mod_cast (show 0 < ambient by omega)
    have hLevel : (sieveLevel exponent ambient : ℝ) ≤
        (ambient : ℝ) ^ exponent := by
      unfold sieveLevel
      exact Nat.floor_le (Real.rpow_nonneg hAmbientPositive.le exponent)
    have hPow : (sieveLevel exponent ambient : ℝ) ^ power ≤
        ((ambient : ℝ) ^ exponent) ^ power :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLevel power
    calc
      constant * (sieveLevel exponent ambient : ℝ) ^ power / ambient ≤
          constant * ((ambient : ℝ) ^ exponent) ^ power / ambient :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hPow hConstant)
          (Nat.cast_nonneg ambient)
      _ = constant * (ambient : ℝ) ^ (-gap) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hAmbientPositive.le]
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        rw [mul_assoc, ← Real.rpow_add hAmbientPositive]
        congr 2
        dsimp only [gap]
        ring
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg
      (mul_nonneg hConstant (pow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)
  · exact hUpper
  · simpa using
      ((tendsto_rpow_neg_atTop hGap).comp
        tendsto_natCast_atTop_atTop).const_mul constant

theorem tendsto_shiftedPairEuler_zeroMoment_div_ambient
    (terms moment : ℕ) {exponent : ℝ}
    (hExponent : 0 < exponent)
    (hSmall : exponent *
      (shiftedPairEulerZeroMomentExponent terms moment : ℕ) < 1) :
    Tendsto (fun ambient : ℕ =>
      shiftedPairNaturalEulerProduct terms
          (assignmentPrimeRange (sieveLevel exponent ambient) terms) 0 ^ moment /
        ambient) atTop (𝓝 0) := by
  have hLevel : ∀ᶠ ambient : ℕ in atTop,
      1 ≤ sieveLevel exponent ambient :=
    (tendsto_sieveLevel_atTop hExponent).eventually_ge_atTop 1
  have hAmbient : ∀ᶠ ambient : ℕ in atTop, 0 < ambient :=
    eventually_gt_atTop 0
  have hUpper : ∀ᶠ ambient : ℕ in atTop,
      shiftedPairNaturalEulerProduct terms
          (assignmentPrimeRange (sieveLevel exponent ambient) terms) 0 ^ moment /
          ambient ≤
        shiftedPairEulerZeroMomentConstant terms moment *
          (sieveLevel exponent ambient : ℝ) ^
            shiftedPairEulerZeroMomentExponent terms moment /
          ambient := by
    filter_upwards [hLevel, hAmbient] with ambient hLevel hAmbient
    have hBase := shiftedPairNaturalEulerProduct_zero_le_levelPower
      (terms := terms) hLevel
    have hBaseNonnegative := shiftedPairNaturalEulerProduct_nonnegative
      terms (assignmentPrimeRange (sieveLevel exponent ambient) terms) 0
    have hPower := pow_le_pow_left₀ hBaseNonnegative hBase moment
    apply div_le_div_of_nonneg_right
    · calc
        shiftedPairNaturalEulerProduct terms
            (assignmentPrimeRange (sieveLevel exponent ambient) terms) 0 ^ moment ≤
          (Real.exp (normalizedAllocationLocalWeightConstant terms) *
            (sieveLevel exponent ambient : ℝ) ^
              shiftedPairEulerZeroGrowthExponent terms) ^ moment := hPower
        _ = shiftedPairEulerZeroMomentConstant terms moment *
            (sieveLevel exponent ambient : ℝ) ^
              shiftedPairEulerZeroMomentExponent terms moment := by
          unfold shiftedPairEulerZeroMomentConstant
            shiftedPairEulerZeroMomentExponent
          rw [mul_pow, ← pow_mul]
    · exact_mod_cast hAmbient.le
  apply squeeze_zero'
  · filter_upwards [hAmbient] with ambient hAmbient
    exact div_nonneg
      (pow_nonneg (shiftedPairNaturalEulerProduct_nonnegative
        terms (assignmentPrimeRange (sieveLevel exponent ambient) terms) 0) _)
      (by positivity)
  · exact hUpper
  · exact tendsto_constant_mul_sieveLevel_pow_div_zero
      (shiftedPairEulerZeroMomentConstant terms moment)
      (shiftedPairEulerZeroMomentConstant_nonnegative terms moment)
      (shiftedPairEulerZeroMomentExponent terms moment) hSmall

end Submission.SieveShiftedEulerZeroDecay
