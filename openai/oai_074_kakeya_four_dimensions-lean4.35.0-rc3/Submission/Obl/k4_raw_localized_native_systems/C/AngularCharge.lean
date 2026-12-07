import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_raw_localized_native_systems.C

open Filter

/-- The angular error from full-time binning depends on the relative pure
profile only. No absolute bound on the exponent at depth zero is used. -/
theorem angular_pair_charge_toReal {N κ σ S u τ f₀ fr : ℝ} (hN : 0 < N)
    (hκ : 0 ≤ κ) (κL : ℕ) :
    (ENNReal.ofReal (N ^ (-S * u + 2 * τ)) * ((9 * κL : ℕ) : ENNReal) *
      (ENNReal.ofReal (N ^ (-f₀ + τ)) *
        ENNReal.ofReal (256 * κ ^ 4 * σ ^ 2 * (κ * N ^ fr)))).toReal =
      2304 * (κL : ℝ) * κ ^ 5 * σ ^ 2 * N ^ (-S * u + 3 * τ + fr - f₀) := by
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  have hpow : N ^ (-S * u + 3 * τ + fr - f₀) =
      N ^ (-S * u + 2 * τ) * N ^ (-f₀ + τ) * N ^ fr := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1
    ring
  rw [hpow]
  push_cast
  ring

/-- The original short-list and block-time budgets turn the full angular
error into one fixed negative power, times a subpower source slack. -/
theorem angular_pair_charge_le {N κ σ S u τ f₀ fr h : ℝ} {κL : ℕ}
    (hN : 1 ≤ N) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hlist : (κL : ℝ) ≤ 2 * κ) (htime : σ ≤ 3 * N ^ h)
    (hprofile : fr - f₀ + 3 * τ + 2 * h ≤ S * u / 2) :
    (ENNReal.ofReal (N ^ (-S * u + 2 * τ)) * ((9 * κL : ℕ) : ENNReal) *
      (ENNReal.ofReal (N ^ (-f₀ + τ)) *
        ENNReal.ofReal (256 * κ ^ 4 * σ ^ 2 * (κ * N ^ fr)))).toReal ≤
      41472 * κ ^ 6 * N ^ (-(S * u) / 2) := by
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  rw [angular_pair_charge_toReal hN0 hκ]
  have hpow : (N ^ h) ^ 2 * N ^ (-S * u + 3 * τ + fr - f₀) =
      N ^ (-S * u + 3 * τ + fr - f₀ + 2 * h) := by
    rw [pow_two, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  calc
    _ ≤ 2304 * (2 * κ) * κ ^ 5 * (3 * N ^ h) ^ 2 *
        N ^ (-S * u + 3 * τ + fr - f₀) := by gcongr
    _ = 41472 * κ ^ 6 *
        ((N ^ h) ^ 2 * N ^ (-S * u + 3 * τ + fr - f₀)) := by ring
    _ = 41472 * κ ^ 6 * N ^ (-S * u + 3 * τ + fr - f₀ + 2 * h) := by rw [hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hprofile])) (by positivity)

theorem ceil_slack_le_two {κ : ℝ} (hκ : 1 ≤ κ) : (⌈κ⌉₊ : ℝ) ≤ 2 * κ := by
  have hceil : (⌈κ⌉₊ : ℝ) < κ + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

theorem dyadic_strip_scale_le {N h : ℝ} {T : ℕ} (hT : (2 : ℝ) ^ T ≤ N ^ h) :
    (1 : ℝ) + 2 ^ (T + 1) ≤ 3 * N ^ h := by
  have hone : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

/-- The original angular error has a fixed power tail on the same selected
source sequence; the entire relative pure-profile dependence stays explicit. -/
theorem eventually_angular_pair_charge {N κ σ : ℕ → ℝ} {κL : ℕ → ℕ}
    (hN : ∀ n, 1 ≤ N n) (hNt : Tendsto N atTop atTop) (hκ : ∀ n, 1 ≤ κ n)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, κ n ≤ N n ^ ε)
    {S u τ f₀ fr h : ℝ} (hSu : 0 < S * u)
    (hprofile : fr - f₀ + 3 * τ + 2 * h ≤ S * u / 2)
    (hdata : ∀ᶠ n in atTop, 0 ≤ σ n ∧ (κL n : ℝ) ≤ 2 * κ n ∧ σ n ≤ 3 * N n ^ h) :
    ∀ᶠ n in atTop,
      (ENNReal.ofReal (N n ^ (-S * u + 2 * τ)) * ((9 * κL n : ℕ) : ENNReal) *
        (ENNReal.ofReal (N n ^ (-f₀ + τ)) *
          ENNReal.ofReal (256 * κ n ^ 4 * σ n ^ 2 * (κ n * N n ^ fr)))).toReal ≤
        N n ^ (-(S * u) / 4) := by
  have hbudget := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 6 (show -(S * u) / 2 < -(S * u) / 4 by linarith)
    (show (0 : ℝ) ≤ 41472 by norm_num)
  filter_upwards [hdata, hbudget] with n hn hnB
  exact (angular_pair_charge_le (hN n) (by linarith [hκ n]) hn.1 hn.2.1 hn.2.2 hprofile).trans hnB.le

end Submission.Obl.k4_raw_localized_native_systems.C
