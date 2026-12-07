import Submission.SieveSelbergEulerLocalNorm
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

open scoped BigOperators

namespace Submission.SieveSelbergEulerProductBound

open Finset
open Submission.SieveSelbergEulerLocalNorm

noncomputable def reciprocalEulerExceptionalNorm
    (wModulus : ℕ) : ℝ :=
  ∏ prime ∈ wModulus.primeFactors, (1 + (prime : ℝ)⁻¹)

noncomputable def reciprocalEulerPSeriesNorm : ℝ :=
  ∑' value : ℕ, 4 * (value : ℝ)⁻¹ ^ 2

noncomputable def reciprocalEulerGlobalNormBound
    (wModulus : ℕ) : ℝ :=
  reciprocalEulerExceptionalNorm wModulus *
    Real.exp reciprocalEulerPSeriesNorm

lemma summable_reciprocalEulerPSeriesNorm :
    Summable fun value : ℕ => 4 * (value : ℝ)⁻¹ ^ 2 := by
  have hSeries : Summable fun value : ℕ => ((value : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa only [inv_pow] using hSeries.mul_left 4

lemma reciprocalEulerExceptionalNorm_nonnegative
    (wModulus : ℕ) :
    0 ≤ reciprocalEulerExceptionalNorm wModulus := by
  unfold reciprocalEulerExceptionalNorm
  positivity

lemma reciprocalEulerGlobalNormBound_nonnegative
    (wModulus : ℕ) :
    0 ≤ reciprocalEulerGlobalNormBound wModulus := by
  unfold reciprocalEulerGlobalNormBound
  exact mul_nonneg (reciprocalEulerExceptionalNorm_nonnegative wModulus)
    (Real.exp_pos _).le

lemma exceptional_product_le
    {wModulus : ℕ} (hW : 0 < wModulus) (bound : ℕ) :
    (∏ prime ∈ bound.primesBelow,
        if wModulus.Coprime prime then 1 else 1 + (prime : ℝ)⁻¹) ≤
      reciprocalEulerExceptionalNorm wModulus := by
  let exceptionalPrimes :=
    bound.primesBelow.filter fun prime => ¬wModulus.Coprime prime
  have hRewrite :
      (∏ prime ∈ bound.primesBelow,
          if wModulus.Coprime prime then 1 else 1 + (prime : ℝ)⁻¹) =
        ∏ prime ∈ exceptionalPrimes, (1 + (prime : ℝ)⁻¹) := by
    simp only [exceptionalPrimes, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro prime hPrime
    by_cases hCoprime : wModulus.Coprime prime <;> simp [hCoprime]
  rw [hRewrite, reciprocalEulerExceptionalNorm]
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro prime hPrime
    have hPrimeBelow := (mem_filter.mp hPrime).1
    have hPrimeNat := Nat.prime_of_mem_primesBelow hPrimeBelow
    have hNotCoprime := (mem_filter.mp hPrime).2
    have hDivides : prime ∣ wModulus := by
      by_contra hNotDivides
      exact hNotCoprime
        ((hPrimeNat.coprime_iff_not_dvd.mpr hNotDivides).symm)
    exact Nat.mem_primeFactors.mpr ⟨hPrimeNat, hDivides, hW.ne'⟩
  · intro prime hPrime
    positivity
  · intro prime hPrime hNotExceptional
    exact le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg prime))

lemma pSeries_product_le (bound : ℕ) :
    (∏ prime ∈ bound.primesBelow,
        (1 + 4 * (prime : ℝ)⁻¹ ^ 2)) ≤
      Real.exp reciprocalEulerPSeriesNorm := by
  calc
    (∏ prime ∈ bound.primesBelow,
        (1 + 4 * (prime : ℝ)⁻¹ ^ 2)) ≤
      Real.exp (∑ prime ∈ bound.primesBelow,
        4 * (prime : ℝ)⁻¹ ^ 2) :=
      Real.prod_one_add_le_exp_sum _ (fun prime => by positivity)
    _ ≤ Real.exp reciprocalEulerPSeriesNorm := by
      rw [Real.exp_le_exp]
      exact summable_reciprocalEulerPSeriesNorm.sum_le_tsum
        bound.primesBelow (fun value hValue => by positivity)

theorem localNorm_product_le_globalBound
    {wModulus : ℕ} (hW : 0 < wModulus) (bound : ℕ) :
    (∏ prime ∈ bound.primesBelow,
        reciprocalEulerCorrectionLocalNorm wModulus prime) ≤
      reciprocalEulerGlobalNormBound wModulus := by
  calc
    (∏ prime ∈ bound.primesBelow,
        reciprocalEulerCorrectionLocalNorm wModulus prime) ≤
      ∏ prime ∈ bound.primesBelow,
        ((if wModulus.Coprime prime then 1 else 1 + (prime : ℝ)⁻¹) *
          (1 + 4 * (prime : ℝ)⁻¹ ^ 2)) := by
      apply Finset.prod_le_prod₀
      · intro prime hPrime
        unfold reciprocalEulerCorrectionLocalNorm
        positivity
      · intro prime hPrime
        exact reciprocalEulerCorrectionLocalNorm_le wModulus
          (Nat.prime_of_mem_primesBelow hPrime)
    _ = (∏ prime ∈ bound.primesBelow,
          if wModulus.Coprime prime then 1 else 1 + (prime : ℝ)⁻¹) *
        (∏ prime ∈ bound.primesBelow,
          (1 + 4 * (prime : ℝ)⁻¹ ^ 2)) := by
      rw [Finset.prod_mul_distrib]
    _ ≤ reciprocalEulerExceptionalNorm wModulus *
        Real.exp reciprocalEulerPSeriesNorm := by
      exact mul_le_mul (exceptional_product_le hW bound)
        (pSeries_product_le bound) (by positivity)
        (reciprocalEulerExceptionalNorm_nonnegative wModulus)
    _ = reciprocalEulerGlobalNormBound wModulus := rfl

end Submission.SieveSelbergEulerProductBound
