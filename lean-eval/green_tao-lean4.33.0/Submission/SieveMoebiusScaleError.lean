import Submission.SieveMoebiusUniformFinite
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators

namespace Submission.SieveMoebiusScaleError

open Finset
open Submission.SieveExpansion
open Submission.SieveMoebiusLSeries
open Submission.SieveSelbergNormalization

theorem coprimeMoebiusLogTransform_sub_scale
    {first second : ℝ} (hFirst : first ≠ 0) (hSecond : second ≠ 0)
    (bound modulus : ℕ) :
    coprimeMoebiusLogTransform first bound modulus -
        coprimeMoebiusLogTransform second bound modulus =
      Real.log (first / second) *
        coprimeMoebiusReciprocalSum bound modulus := by
  rw [coprimeMoebiusLogTransform_eq_partialSums hFirst,
    coprimeMoebiusLogTransform_eq_partialSums hSecond,
    Real.log_div hFirst hSecond]
  ring

lemma abs_coprimeMoebiusReciprocalSum_le_harmonic
    (bound modulus : ℕ) :
    |coprimeMoebiusReciprocalSum bound modulus| ≤
      (harmonic bound : ℝ) := by
  rw [coprimeMoebiusReciprocalSum]
  calc
    |∑ divisor ∈ coprimeDivisorSupport bound modulus,
        (ArithmeticFunction.moebius divisor : ℝ) / divisor| ≤
      ∑ divisor ∈ coprimeDivisorSupport bound modulus,
        |(ArithmeticFunction.moebius divisor : ℝ) / divisor| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ divisor ∈ coprimeDivisorSupport bound modulus,
        (divisor : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      rw [abs_div]
      nth_rewrite 2 [abs_of_nonneg (Nat.cast_nonneg divisor)]
      rw [div_eq_mul_inv]
      have hMu : |(ArithmeticFunction.moebius divisor : ℝ)| ≤ 1 := by
        norm_cast
        exact ArithmeticFunction.abs_moebius_le_one
      simpa using mul_le_mul_of_nonneg_right hMu (inv_nonneg.mpr (Nat.cast_nonneg divisor))
    _ ≤ ∑ divisor ∈ Icc 1 bound, (divisor : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro divisor hDivisor
        exact (mem_coprimeDivisorSupport.mp hDivisor).1
      · intro divisor hDivisor hNot
        positivity
    _ = (harmonic bound : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast]

lemma abs_coprimeMoebiusReciprocalSum_le_one_add_log
    (bound modulus : ℕ) :
    |coprimeMoebiusReciprocalSum bound modulus| ≤
      1 + Real.log bound := by
  exact (abs_coprimeMoebiusReciprocalSum_le_harmonic bound modulus).trans
    (by exact_mod_cast harmonic_le_one_add_log bound)

theorem abs_coprimeMoebiusLogTransform_sub_scale_le
    {first second : ℝ} (hFirst : first ≠ 0) (hSecond : second ≠ 0)
    (bound modulus : ℕ) :
    |coprimeMoebiusLogTransform first bound modulus -
        coprimeMoebiusLogTransform second bound modulus| ≤
      |Real.log (first / second)| * (1 + Real.log bound) := by
  rw [coprimeMoebiusLogTransform_sub_scale hFirst hSecond,
    abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_coprimeMoebiusReciprocalSum_le_one_add_log bound modulus)
    (abs_nonneg _)

end Submission.SieveMoebiusScaleError
