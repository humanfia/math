import Mathlib

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-! Polynomial losses in the dyadic scale are subpower in the resolution. -/

namespace Submission.Lib.K4ModelReduction

open Filter Asymptotics

/-- The logarithmic count losses in DK4 and in the original slope ceiling
are subpower after setting the resolution to `2^k`. -/
theorem eventually_polynomial_le_resolution_power (C : ℝ) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * ((k : ℝ) + 1) ^ m ≤ ((2 : ℝ) ^ k) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ (ε / 2)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hsmall : (fun k : ℕ => C * (k : ℝ) ^ m) =o[atTop] (fun k : ℕ => r ^ k) :=
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m hr).const_mul_left C
  have hshift : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id
  filter_upwards [hshift.eventually hsmall.eventuallyLE, eventually_ge_atTop 1] with k hk hk1
  have hpoly : C * ((k : ℝ) + 1) ^ m ≤ r ^ (k + 1) := by
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (pow_nonneg (zero_le_one.trans hr.le) (k + 1))] using hk)
  refine hpoly.trans ?_
  dsimp [r]
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  push_cast
  nlinarith

/-- The original common time mass is larger than every fixed inverse power
of the resolution, eventually. -/
theorem eventually_resolution_neg_power_le_time_mass {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((2 : ℝ) ^ k) ^ (-ε) ≤ c / ((k : ℝ) + 1) ^ 2 := by
  filter_upwards [eventually_polynomial_le_resolution_power c⁻¹ 2 hε] with k hk
  have hN : 0 < ((2 : ℝ) ^ k) ^ ε := by positivity
  rw [Real.rpow_neg (by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < ((k : ℝ) + 1) ^ 2)).2
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hN).2
  have hh := (mul_le_mul_of_nonneg_left hk hc.le)
  simpa only [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] using hh

end Submission.Lib.K4ModelReduction
