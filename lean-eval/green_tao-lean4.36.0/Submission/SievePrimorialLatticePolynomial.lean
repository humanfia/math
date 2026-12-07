import Submission.SievePrimorialBudgetAdmissibility

open scoped BigOperators

namespace Submission.SievePrimorialLatticePolynomial

open Finset
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SievePrimorialLinearForms
open Submission.SieveWrapCells

lemma squarefreeDivisorAssignments_card_le_level_pow
    (level forms : ℕ) :
    (squarefreeDivisorAssignments level forms).card ≤
      level ^ (2 * forms) := by
  classical
  calc
    (squarefreeDivisorAssignments level forms).card ≤
        (divisorAssignments level forms).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = level ^ (2 * forms) := by
      simp [divisorAssignments, divisorPairSupport, divisorSupport]
      rw [mul_pow, ← pow_add]
      congr 1
      omega

lemma majorantNormalizer_le_two
    {wModulus level : ℕ} (hW : 0 < wModulus) (hLevel : 2 ≤ level) :
    majorantNormalizer wModulus level ≤ 2 := by
  have hLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hLog : (1 / 2 : ℝ) ≤ Real.log level := by
    exact hLogTwo.trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hLevel))
  have hLogPositive : 0 < Real.log level := by linarith
  have hRatio : ((Nat.totient wModulus : ℝ) / wModulus) ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hW)).2
    exact_mod_cast Nat.totient_le wModulus
  unfold majorantNormalizer
  rw [div_le_iff₀ hLogPositive]
  nlinarith

lemma log_nat_le_natCast {level : ℕ} (hLevel : 1 ≤ level) :
    Real.log level ≤ (level : ℝ) := by
  have hLevelPositive : (0 : ℝ) < level := by exact_mod_cast hLevel
  linarith [Real.log_le_sub_one_of_pos hLevelPositive]

noncomputable def primorialConfigurationLatticePolynomialConstant
    (arity forms coefficientBound : ℕ) : ℝ :=
  (2 : ℝ) ^ forms *
    (affineWrapPatternSupport arity forms coefficientBound).card *
    (2 * arity)

lemma primorialConfigurationLatticePolynomialConstant_nonnegative
    (arity forms coefficientBound : ℕ) :
    0 ≤ primorialConfigurationLatticePolynomialConstant
      arity forms coefficientBound := by
  unfold primorialConfigurationLatticePolynomialConstant
  positivity

theorem primorialNormalizedConfigurationLatticeErrorBound_le_polynomial
    {cutoff level arity forms coefficientBound ambient : ℕ}
    (hLevel : 3 ≤ level) (hAmbient : 0 < ambient) :
    primorialNormalizedConfigurationLatticeErrorBound
        cutoff level arity forms coefficientBound ambient ≤
      primorialConfigurationLatticePolynomialConstant
          arity forms coefficientBound *
        (level : ℝ) ^ (6 * forms) / ambient := by
  have hNormalizerNonnegative :
      0 ≤ majorantNormalizer (primorial cutoff) level :=
    Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative
      (by omega) (primorial_pos cutoff)
  have hNormalizerPow :
      majorantNormalizer (primorial cutoff) level ^ forms ≤ (2 : ℝ) ^ forms :=
    pow_le_pow_left₀ hNormalizerNonnegative
      (majorantNormalizer_le_two (primorial_pos cutoff) (by omega)) forms
  have hCard :
      ((squarefreeDivisorAssignments level forms).card : ℝ) ≤
        (level : ℝ) ^ (2 * forms) := by
    exact_mod_cast squarefreeDivisorAssignments_card_le_level_pow level forms
  have hLogNonnegative : 0 ≤ Real.log level :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ level by omega))
  have hLogPow : Real.log level ^ (2 * forms) ≤
      (level : ℝ) ^ (2 * forms) :=
    pow_le_pow_left₀ hLogNonnegative (log_nat_le_natCast (by omega)) _
  have hPower :
      (level : ℝ) ^ (2 * forms) *
          (level : ℝ) ^ (2 * forms) *
          (level : ℝ) ^ (2 * forms) =
        (level : ℝ) ^ (6 * forms) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  unfold primorialNormalizedConfigurationLatticeErrorBound
  calc
    majorantNormalizer (primorial cutoff) level ^ forms *
        ((squarefreeDivisorAssignments level forms).card *
          Real.log level ^ (2 * forms) *
            ((affineWrapPatternSupport arity forms coefficientBound).card *
              (2 * arity * level ^ (2 * forms) / ambient))) ≤
      (2 : ℝ) ^ forms *
        ((level : ℝ) ^ (2 * forms) *
          (level : ℝ) ^ (2 * forms) *
            ((affineWrapPatternSupport arity forms coefficientBound).card *
              (2 * arity * level ^ (2 * forms) / ambient))) := by
        gcongr
    _ = primorialConfigurationLatticePolynomialConstant
          arity forms coefficientBound *
        (level : ℝ) ^ (6 * forms) / ambient := by
      unfold primorialConfigurationLatticePolynomialConstant
      rw [← hPower]
      ring

end Submission.SievePrimorialLatticePolynomial
