import Submission.SieveShiftedBinaryAssembly
import Submission.SievePrimorialLinearFormsCondition
import Submission.SieveShiftedEulerZeroDecay

open scoped BigOperators Topology

namespace Submission.SieveShiftedBinaryLatticeDecay

open Filter Finset
open Submission.RelativeSzemeredi
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveMajorant
open Submission.SievePrimorialLatticeDiagonal
open Submission.SievePrimorialLatticePolynomial
open Submission.SievePrimorialLinearFormsCondition
open Submission.SieveShiftedBinaryAssembly
open Submission.SieveShiftedEulerZeroDecay

noncomputable def shiftedConfigurationLatticePolynomialConstant (terms : ℕ) : ℝ :=
  (2 : ℝ) ^ terms * 2 ^ terms * 2

lemma shiftedConfigurationLatticePolynomialConstant_nonnegative (terms : ℕ) :
    0 ≤ shiftedConfigurationLatticePolynomialConstant terms := by
  unfold shiftedConfigurationLatticePolynomialConstant
  positivity

theorem shiftedNormalizedConfigurationLatticeErrorBound_le_polynomial
    {cutoff level terms ambient : ℕ} (hLevel : 3 ≤ level)
    (hAmbient : 0 < ambient) :
    shiftedNormalizedConfigurationLatticeErrorBound cutoff level terms ambient ≤
      shiftedConfigurationLatticePolynomialConstant terms *
        (level : ℝ) ^ (6 * terms) / ambient := by
  have hNormalizerNonnegative :
      0 ≤ majorantNormalizer (primorial cutoff) level :=
    Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
      hLevel (primorial_pos cutoff)
  have hNormalizerPow :
      majorantNormalizer (primorial cutoff) level ^ terms ≤ (2 : ℝ) ^ terms :=
    pow_le_pow_left₀ hNormalizerNonnegative
      (majorantNormalizer_le_two (primorial_pos cutoff) (by omega)) terms
  have hCard :
      ((squarefreeDivisorAssignments level terms).card : ℝ) ≤
        (level : ℝ) ^ (2 * terms) := by
    exact_mod_cast squarefreeDivisorAssignments_card_le_level_pow level terms
  have hLogNonnegative : 0 ≤ Real.log level :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ level by omega))
  have hLogPow : Real.log level ^ (2 * terms) ≤
      (level : ℝ) ^ (2 * terms) :=
    pow_le_pow_left₀ hLogNonnegative (log_nat_le_natCast (by omega)) _
  have hPower :
      (level : ℝ) ^ (2 * terms) *
          (level : ℝ) ^ (2 * terms) *
          (level : ℝ) ^ (2 * terms) =
        (level : ℝ) ^ (6 * terms) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  unfold shiftedNormalizedConfigurationLatticeErrorBound
  calc
    majorantNormalizer (primorial cutoff) level ^ terms *
        ((squarefreeDivisorAssignments level terms).card *
          Real.log level ^ (2 * terms) *
            (2 ^ terms * (2 * level ^ (2 * terms) / ambient))) ≤
      (2 : ℝ) ^ terms *
        ((level : ℝ) ^ (2 * terms) *
          (level : ℝ) ^ (2 * terms) *
            (2 ^ terms * (2 * level ^ (2 * terms) / ambient))) := by
      gcongr
    _ = shiftedConfigurationLatticePolynomialConstant terms *
        (level : ℝ) ^ (6 * terms) / ambient := by
      unfold shiftedConfigurationLatticePolynomialConstant
      rw [← hPower]
      ring

theorem tendsto_shiftedNormalizedConfigurationLatticeErrorBound_sieveLevel_zero
    (cutoff terms : ℕ) {exponent : ℝ} (hExponent : 0 < exponent)
    (hSmall : exponent * (6 * terms : ℕ) < 1) :
    Tendsto (fun ambient : ℕ =>
      shiftedNormalizedConfigurationLatticeErrorBound cutoff
        (sieveLevel exponent ambient) terms ambient) atTop (𝓝 0) := by
  have hLevel : ∀ᶠ ambient : ℕ in atTop, 3 ≤ sieveLevel exponent ambient :=
    (tendsto_sieveLevel_atTop hExponent).eventually_ge_atTop 3
  have hPositive : ∀ᶠ ambient : ℕ in atTop, 0 < ambient :=
    eventually_gt_atTop 0
  have hUpper : ∀ᶠ ambient : ℕ in atTop,
      shiftedNormalizedConfigurationLatticeErrorBound cutoff
          (sieveLevel exponent ambient) terms ambient ≤
        shiftedConfigurationLatticePolynomialConstant terms *
          (sieveLevel exponent ambient : ℝ) ^ (6 * terms) / ambient := by
    filter_upwards [hLevel, hPositive] with ambient hLevel hAmbient
    exact shiftedNormalizedConfigurationLatticeErrorBound_le_polynomial
      hLevel hAmbient
  apply squeeze_zero'
  · filter_upwards [hLevel, hPositive] with ambient hLevel hAmbient
    unfold shiftedNormalizedConfigurationLatticeErrorBound
    exact mul_nonneg
      (pow_nonneg
        (Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
          hLevel (primorial_pos cutoff)) terms)
      (by positivity)
  · exact hUpper
  · exact tendsto_constant_mul_sieveLevel_pow_div_zero
      (shiftedConfigurationLatticePolynomialConstant terms)
      (shiftedConfigurationLatticePolynomialConstant_nonnegative terms)
      (6 * terms) hSmall

lemma sieveExponent_mul_six_correlationTerms_lt_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms : ℕ}
    (hTerms : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount) :
    sieveExponent length hLength density hDensity hDensityUpper *
        (6 * terms : ℕ) < 1 := by
  have hComplexity : terms <
      sieveComplexity length hLength density hDensity hDensityUpper := by
    let budget := relativeBudget length hLength density hDensity hDensityUpper
    change terms ≤ budget.correlationTermCount at hTerms
    change terms < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  have hComplexityPositive : (0 : ℝ) <
      (((100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
        128 ^ sieveComplexity length hLength density hDensity hDensityUpper : ℕ) : ℝ)) := by
    exact_mod_cast Nat.mul_pos
      (Nat.mul_pos (by norm_num)
        (pow_pos (sieveComplexity_pos length hLength density hDensity hDensityUpper) 5))
      (pow_pos (by norm_num) _)
  have hComplexityOne : 1 ≤
      sieveComplexity length hLength density hDensity hDensityUpper :=
    sieveComplexity_pos length hLength density hDensity hDensityUpper
  have hComplexityFifth :
      sieveComplexity length hLength density hDensity hDensityUpper ≤
        sieveComplexity length hLength density hDensity hDensityUpper ^ 5 := by
    simpa using Nat.pow_le_pow_right hComplexityOne (show 1 ≤ 5 by omega)
  have hExponential : 1 ≤
      128 ^ sieveComplexity length hLength density hDensity hDensityUpper :=
    Nat.one_le_pow
      (sieveComplexity length hLength density hDensity hDensityUpper) 128 (by norm_num)
  have hSixTerms : 6 * terms <
      100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
        128 ^ sieveComplexity length hLength density hDensity hDensityUpper := by
    calc
      6 * terms < 6 * sieveComplexity length hLength density hDensity hDensityUpper :=
        Nat.mul_lt_mul_of_pos_left hComplexity (by norm_num)
      _ ≤ 100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 := by
        exact Nat.mul_le_mul (by norm_num) hComplexityFifth
      _ ≤ 100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5 *
          128 ^ sieveComplexity length hLength density hDensity hDensityUpper := by
        simpa only [mul_one] using Nat.mul_le_mul_left
          (100 * sieveComplexity length hLength density hDensity hDensityUpper ^ 5)
            hExponential
  unfold sieveExponent
  rw [inv_mul_eq_div, div_lt_one hComplexityPositive]
  exact_mod_cast hSixTerms

theorem eventually_all_shiftedNormalizedConfigurationLatticeErrorBound_le_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) :
    ∀ᶠ ambient : ℕ in atTop,
      ∀ terms ∈ Icc 2
        (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount,
        shiftedNormalizedConfigurationLatticeErrorBound cutoff
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            terms ambient ≤ 1 := by
  rw [Finset.eventually_all]
  intro terms hTerms
  have hTermsBound : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount :=
    (Finset.mem_Icc.mp hTerms).2
  have hLimit := tendsto_shiftedNormalizedConfigurationLatticeErrorBound_sieveLevel_zero
    cutoff terms
    (sieveExponent_pos length hLength density hDensity hDensityUpper)
    (sieveExponent_mul_six_correlationTerms_lt_one
      length hLength density hDensity hDensityUpper hTermsBound)
  exact ((tendsto_order.1 hLimit).2 1 zero_lt_one).mono fun ambient hAmbient => hAmbient.le

end Submission.SieveShiftedBinaryLatticeDecay
