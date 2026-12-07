import Submission.SievePatternOneFormBound

open scoped BigOperators

namespace Submission.SieveSelbergUniformEulerBound

open Finset
open Submission.SieveExpansion
open Submission.SieveSelbergEulerAsymptotic
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergEulerHarmonic
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergEulerSummable

theorem coprimeSquarefreeTotientReciprocalSum_div_log_le_globalNorm
    {level modulus : ℕ} (hLevel : 3 ≤ level) (hModulus : 0 < modulus) :
    coprimeSquarefreeTotientReciprocalSum level modulus / Real.log level ≤
      2 * reciprocalEulerGlobalNormBound modulus := by
  rw [coprimeSquarefreeTotientReciprocalSum_eq_harmonicSum]
  unfold reciprocalEulerCorrectionHarmonicSum
  rw [Finset.sum_div]
  calc
    (∑ divisor ∈ Icc 1 level,
        reciprocalEulerCorrection modulus divisor *
          (harmonic (level / divisor) : ℝ) / Real.log level) =
        ∑ divisor ∈ Icc 1 level,
          reciprocalEulerCorrection modulus divisor *
            ((harmonic (level / divisor) : ℝ) / Real.log level) := by
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      ring
    _ ≤ ∑ divisor ∈ Icc 1 level,
        |reciprocalEulerCorrection modulus divisor| *
          |(harmonic (level / divisor) : ℝ) / Real.log level| := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      rw [← abs_mul]
      exact le_abs_self _
    _ ≤ ∑ divisor ∈ Icc 1 level,
        2 * |reciprocalEulerCorrection modulus divisor| := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      have hKernel := abs_normalizedHarmonicKernel_le_two hLevel hDivisor
      nlinarith [abs_nonneg (reciprocalEulerCorrection modulus divisor)]
    _ = 2 * ∑ divisor ∈ Icc 1 level,
        |reciprocalEulerCorrection modulus divisor| := by
      rw [Finset.mul_sum]
    _ ≤ 2 * ∑ divisor ∈ range (level + 1),
        |reciprocalEulerCorrection modulus divisor| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro divisor hDivisor
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hDivisor).2)
      · intro divisor hDivisor hNotDivisor
        exact abs_nonneg _
    _ ≤ 2 * reciprocalEulerGlobalNormBound modulus := by
      exact mul_le_mul_of_nonneg_left
        (sum_range_abs_reciprocalEulerCorrection_le hModulus (level + 1))
        (by norm_num)

theorem majorantNormalizer_mul_eulerModel_mul_squarefree_le_globalNorm
    {level wModulus factorsProduct : ℕ}
    (hLevel : 3 ≤ level) (hW : 0 < wModulus)
    (hFactors : 0 < factorsProduct)
    (hCoprime : wModulus.Coprime factorsProduct) :
    majorantNormalizer wModulus level *
        oneFormSelbergEulerModel level (wModulus * factorsProduct) ≤
      2 * ((wModulus : ℝ) / Nat.totient wModulus) *
        (((factorsProduct : ℝ) / Nat.totient factorsProduct) ^ 2) *
          reciprocalEulerGlobalNormBound (wModulus * factorsProduct) := by
  have hLog : Real.log (level : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < level by omega)))
  have hWReal : (wModulus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  have hFactorsReal : (factorsProduct : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hFactors.ne'
  have hTotientW : (Nat.totient wModulus : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hW))
  have hTotientFactors : (Nat.totient factorsProduct : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.totient_pos.mpr hFactors))
  have hIdentity :
      majorantNormalizer wModulus level *
          oneFormSelbergEulerModel level (wModulus * factorsProduct) =
        ((wModulus : ℝ) / Nat.totient wModulus) *
          (((factorsProduct : ℝ) / Nat.totient factorsProduct) ^ 2) *
            (coprimeSquarefreeTotientReciprocalSum level
              (wModulus * factorsProduct) / Real.log level) := by
    unfold majorantNormalizer oneFormSelbergEulerModel
    rw [Nat.totient_mul hCoprime]
    push_cast
    field_simp
  rw [hIdentity]
  have hScale : 0 ≤
      ((wModulus : ℝ) / Nat.totient wModulus) *
        (((factorsProduct : ℝ) / Nat.totient factorsProduct) ^ 2) := by
    positivity
  have hEuler := coprimeSquarefreeTotientReciprocalSum_div_log_le_globalNorm
    hLevel (Nat.mul_pos hW hFactors)
  calc
    ((wModulus : ℝ) / Nat.totient wModulus) *
          (((factorsProduct : ℝ) / Nat.totient factorsProduct) ^ 2) *
        (coprimeSquarefreeTotientReciprocalSum level
          (wModulus * factorsProduct) / Real.log level) ≤
      ((wModulus : ℝ) / Nat.totient wModulus) *
          (((factorsProduct : ℝ) / Nat.totient factorsProduct) ^ 2) *
        (2 * reciprocalEulerGlobalNormBound
          (wModulus * factorsProduct)) :=
      mul_le_mul_of_nonneg_left hEuler hScale
    _ = _ := by ring

end Submission.SieveSelbergUniformEulerBound
