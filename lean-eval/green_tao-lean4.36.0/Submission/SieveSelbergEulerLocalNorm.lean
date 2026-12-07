import Submission.SieveSelbergEulerCorrection
import Mathlib.NumberTheory.EulerProduct.Basic

open scoped BigOperators Topology

namespace Submission.SieveSelbergEulerLocalNorm

open Finset
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergEulerCorrection

noncomputable def reciprocalEulerCorrectionLocalNorm
    (wModulus prime : ℕ) : ℝ :=
  ∑' exponent : ℕ,
    |reciprocalEulerCorrection wModulus (prime ^ exponent)|

lemma summable_abs_reciprocalEulerCorrection_prime_pow
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    Summable fun exponent : ℕ =>
      |reciprocalEulerCorrection wModulus (prime ^ exponent)| := by
  apply summable_of_ne_finset_zero (s := range 3)
  intro exponent hExponent
  have hThree : 3 ≤ exponent := by
    simp only [mem_range] at hExponent
    omega
  rw [reciprocalEulerCorrection_prime_pow_eq_zero
    wModulus hPrime hThree]
  simp

theorem reciprocalEulerCorrectionLocalNorm_eq
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    reciprocalEulerCorrectionLocalNorm wModulus prime =
      if wModulus.Coprime prime then
        1 + 2 * (((prime : ℝ) * (prime - 1 : ℕ))⁻¹)
      else 1 + (prime : ℝ)⁻¹ := by
  have hOutside : ∀ exponent ∉ range 3,
      |reciprocalEulerCorrection wModulus (prime ^ exponent)| = 0 := by
    intro exponent hExponent
    have hThree : 3 ≤ exponent := by
      simp only [mem_range] at hExponent
      omega
    rw [reciprocalEulerCorrection_prime_pow_eq_zero
      wModulus hPrime hThree]
    simp
  rw [reciprocalEulerCorrectionLocalNorm, tsum_eq_sum hOutside]
  simp only [sum_range_succ, sum_range_zero, zero_add,
      pow_zero, reciprocalEulerCorrection_one, abs_one, pow_one]
  rw [reciprocalEulerCorrection_prime wModulus hPrime,
    reciprocalEulerCorrection_prime_sq wModulus hPrime]
  by_cases hCoprime : wModulus.Coprime prime
  · rw [if_pos hCoprime, if_pos hCoprime, if_pos hCoprime]
    have hNonnegative :
        0 ≤ (((prime : ℝ) * (prime - 1 : ℕ))⁻¹) := by positivity
    rw [abs_of_nonneg hNonnegative, abs_neg,
      abs_of_nonneg hNonnegative]
    ring
  · rw [if_neg hCoprime, if_neg hCoprime, if_neg hCoprime]
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg prime)), abs_zero]
    ring

lemma reciprocalEulerCorrectionLocalNorm_le
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    reciprocalEulerCorrectionLocalNorm wModulus prime ≤
      (if wModulus.Coprime prime then 1 else 1 + (prime : ℝ)⁻¹) *
        (1 + 4 * (prime : ℝ)⁻¹ ^ 2) := by
  rw [reciprocalEulerCorrectionLocalNorm_eq wModulus hPrime]
  by_cases hCoprime : wModulus.Coprime prime
  · rw [if_pos hCoprime, if_pos hCoprime, one_mul]
    have hPrimeReal : 0 < (prime : ℝ) := Nat.cast_pos.mpr hPrime.pos
    have hPredReal : 0 < ((prime - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt hPrime.one_lt)
    have hCore :
        2 / ((prime : ℝ) * (prime - 1 : ℕ)) ≤
          4 / (prime : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hPrimeReal hPredReal)
        (sq_pos_of_pos hPrimeReal)]
      rw [Nat.cast_sub hPrime.one_le]
      have hTwo : (2 : ℝ) ≤ prime := by exact_mod_cast hPrime.two_le
      have hProduct : 0 ≤ (prime : ℝ) * ((prime : ℝ) - 2) :=
        mul_nonneg hPrimeReal.le (sub_nonneg.mpr hTwo)
      norm_num [pow_two] at hProduct ⊢
      nlinarith
    simpa only [div_eq_mul_inv, inv_pow, add_comm] using
      add_le_add_left hCore 1
  · rw [if_neg hCoprime, if_neg hCoprime]
    apply le_mul_of_one_le_right (by positivity)
    exact le_add_of_nonneg_right (by positivity)

theorem tsum_smoothNumbers_abs_reciprocalEulerCorrection
    (wModulus bound : ℕ) :
    (∑' value : bound.smoothNumbers,
        |reciprocalEulerCorrection wModulus value|) =
      ∏ prime ∈ bound.primesBelow,
        reciprocalEulerCorrectionLocalNorm wModulus prime := by
  let correctionNorm : ℕ → ℝ := fun value =>
    |reciprocalEulerCorrection wModulus value|
  have hOne : correctionNorm 1 = 1 := by
    simp [correctionNorm]
  have hMultiplicative :
      ∀ {left right : ℕ}, left.Coprime right →
        correctionNorm (left * right) =
          correctionNorm left * correctionNorm right := by
    intro left right hCoprime
    simp only [correctionNorm]
    rw [(reciprocalEulerCorrection_isMultiplicative wModulus).map_mul_of_coprime hCoprime,
      abs_mul]
  have hLocalSummable : ∀ {prime : ℕ}, prime.Prime →
      Summable fun exponent : ℕ => ‖correctionNorm (prime ^ exponent)‖ := by
    intro prime hPrime
    simpa [correctionNorm, Real.norm_eq_abs] using
      summable_abs_reciprocalEulerCorrection_prime_pow wModulus hPrime
  have hEuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      hOne hMultiplicative hLocalSummable bound
  calc
    (∑' value : bound.smoothNumbers,
        |reciprocalEulerCorrection wModulus value|) =
      ∑' value : bound.smoothNumbers, correctionNorm value := by rfl
    _ = ∏ prime ∈ bound.primesBelow,
        ∑' exponent : ℕ, correctionNorm (prime ^ exponent) :=
      hEuler.2.tsum_eq
    _ = ∏ prime ∈ bound.primesBelow,
        reciprocalEulerCorrectionLocalNorm wModulus prime := by
      apply Finset.prod_congr rfl
      intro prime hPrime
      unfold reciprocalEulerCorrectionLocalNorm correctionNorm
      rfl

end Submission.SieveSelbergEulerLocalNorm
