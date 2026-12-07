import Submission.SievePrimeReciprocalDecay

open scoped BigOperators Topology

namespace Submission.SievePrimorialFactorGrowth

open Filter Finset
open Submission.SievePatternTotientRatio
open Submission.SievePrimeReciprocalDecay
open Submission.SievePrimorialReciprocalSum
open Submission.SieveSelbergEulerProductBound

lemma prime_div_pred_le_one_add_two_inv
    {prime : ℕ} (hPrime : prime.Prime) :
    (prime : ℝ) / ((prime - 1 : ℕ) : ℝ) ≤
      1 + 2 * (prime : ℝ)⁻¹ := by
  have hTwo : 2 ≤ prime := hPrime.two_le
  have hTwoReal : (2 : ℝ) ≤ prime := by exact_mod_cast hTwo
  have hPrimeReal : (0 : ℝ) < prime := by positivity
  have hPredReal : (0 : ℝ) < (prime - 1 : ℕ) := by
    exact_mod_cast (by omega : 0 < prime - 1)
  rw [div_le_iff₀ hPredReal]
  rw [show ((prime - 1 : ℕ) : ℝ) = (prime : ℝ) - 1 by
    rw [Nat.cast_sub (by omega : 1 ≤ prime)]
    norm_num]
  field_simp
  nlinarith

theorem reciprocalEulerExceptionalNorm_primorial_le_exp (cutoff : ℕ) :
    reciprocalEulerExceptionalNorm (primorial cutoff) ≤
      Real.exp (primeReciprocalSum cutoff) := by
  rw [reciprocalEulerExceptionalNorm_primorial]
  exact Real.prod_one_add_le_exp_sum cutoff.primesLE fun prime => by positivity

theorem primorial_div_totient_le_exp_two_mul (cutoff : ℕ) :
    ((primorial cutoff : ℕ) : ℝ) / Nat.totient (primorial cutoff) ≤
      Real.exp (2 * primeReciprocalSum cutoff) := by
  rw [real_div_totient_eq_primeFactorsProduct_of_squarefree
    (primorial_pos cutoff) (squarefree_primorial cutoff), primeFactors_primorial]
  calc
    (∏ prime ∈ cutoff.primesLE,
        (prime : ℝ) / ((prime - 1 : ℕ) : ℝ)) ≤
      ∏ prime ∈ cutoff.primesLE, (1 + 2 * (prime : ℝ)⁻¹) := by
        apply Finset.prod_le_prod₀
        · intro prime hPrime
          positivity
        · intro prime hPrime
          exact prime_div_pred_le_one_add_two_inv
            (Nat.prime_of_mem_primesLE hPrime)
    _ ≤ Real.exp (∑ prime ∈ cutoff.primesLE,
        2 * (prime : ℝ)⁻¹) :=
      Real.prod_one_add_le_exp_sum cutoff.primesLE fun prime => by positivity
    _ = Real.exp (2 * primeReciprocalSum cutoff) := by
      congr 1
      rw [primeReciprocalSum, Finset.mul_sum]

theorem eventually_reciprocalEulerExceptionalNorm_primorial_le_rpow
    {exponent : ℝ} (hExponent : 0 < exponent) :
    ∀ᶠ cutoff : ℕ in atTop,
      reciprocalEulerExceptionalNorm (primorial cutoff) ≤
        (cutoff : ℝ) ^ exponent := by
  have hRatio : ∀ᶠ cutoff : ℕ in atTop,
      primeReciprocalLogRatio cutoff < exponent :=
    (tendsto_order.mp tendsto_primeReciprocalLogRatio).2 exponent hExponent
  filter_upwards [hRatio, eventually_ge_atTop 2] with cutoff hBound hCutoff
  have hLogPositive : 0 < Real.log cutoff :=
    Real.log_pos (by exact_mod_cast hCutoff)
  have hSum : primeReciprocalSum cutoff ≤ exponent * Real.log cutoff := by
    rw [primeReciprocalLogRatio, div_lt_iff₀ hLogPositive] at hBound
    exact hBound.le
  calc
    reciprocalEulerExceptionalNorm (primorial cutoff) ≤
        Real.exp (primeReciprocalSum cutoff) :=
      reciprocalEulerExceptionalNorm_primorial_le_exp cutoff
    _ ≤ Real.exp (exponent * Real.log cutoff) := Real.exp_le_exp.mpr hSum
    _ = (cutoff : ℝ) ^ exponent := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      ring

theorem eventually_primorial_div_totient_le_rpow
    {exponent : ℝ} (hExponent : 0 < exponent) :
    ∀ᶠ cutoff : ℕ in atTop,
      ((primorial cutoff : ℕ) : ℝ) / Nat.totient (primorial cutoff) ≤
        (cutoff : ℝ) ^ exponent := by
  have hHalf : 0 < exponent / 2 := by linarith
  have hRatio : ∀ᶠ cutoff : ℕ in atTop,
      primeReciprocalLogRatio cutoff < exponent / 2 :=
    (tendsto_order.mp tendsto_primeReciprocalLogRatio).2 (exponent / 2) hHalf
  filter_upwards [hRatio, eventually_ge_atTop 2] with cutoff hBound hCutoff
  have hLogPositive : 0 < Real.log cutoff :=
    Real.log_pos (by exact_mod_cast hCutoff)
  have hSum : 2 * primeReciprocalSum cutoff ≤
      exponent * Real.log cutoff := by
    rw [primeReciprocalLogRatio, div_lt_iff₀ hLogPositive] at hBound
    nlinarith
  calc
    ((primorial cutoff : ℕ) : ℝ) / Nat.totient (primorial cutoff) ≤
        Real.exp (2 * primeReciprocalSum cutoff) :=
      primorial_div_totient_le_exp_two_mul cutoff
    _ ≤ Real.exp (exponent * Real.log cutoff) := Real.exp_le_exp.mpr hSum
    _ = (cutoff : ℝ) ^ exponent := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      ring

end Submission.SievePrimorialFactorGrowth
