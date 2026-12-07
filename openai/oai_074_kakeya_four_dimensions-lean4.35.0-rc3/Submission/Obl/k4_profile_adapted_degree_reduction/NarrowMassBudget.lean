import Submission.Obl.k4_profile_adapted_degree_reduction.SourceMass
import Submission.Obl.k4_fixed_budget_quadratic_recovery.Numerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Filter

/-- The narrow half of the genuine grouped preparation pays the retained
strip fraction without any group, state or coefficient-count factor. -/
theorem narrow_group_mass_floor {N α τ κ : ℝ} (hN : 0 < N) (hκ : 0 < κ)
    (hκcap : κ ≤ N^α) (hmargin : 128*N^(-τ) ≤ N^(-23*α)) :
    ENNReal.ofReal (N^(-τ)) ≤ ENNReal.ofReal (N^(-20*α))*
      ENNReal.ofReal (N^(-2*α)*κ⁻¹/128) := by
  have hi : N^(-α) ≤ κ⁻¹ := by
    rw [Real.rpow_neg hN.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hN α) hκ).mpr hκcap
  have he : N^(-20*α)*N^(-2*α)*N^(-α) = N^(-23*α) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ N^(-20*α)*N^(-2*α) by positivity)
  rw [he] at hh
  have hreal : N^(-τ) ≤ N^(-20*α)*(N^(-2*α)*κ⁻¹/128) := by nlinarith
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ N^(-20*α))] using
    ENNReal.ofReal_le_ofReal hreal

/-- The broad half retains a power of the original mass, including the full
original `κ` factor. -/
theorem broad_group_mass_floor {N α κ : ℝ} (hN : 0 < N) (hκ : 0 < κ)
    (hκcap : κ ≤ N^α) (hmargin : 128 ≤ N^α) :
    ENNReal.ofReal (N^(-4*α)) ≤ ENNReal.ofReal (N^(-2*α)*κ⁻¹/128) := by
  have hi : N^(-α) ≤ κ⁻¹ := by
    rw [Real.rpow_neg hN.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hN α) hκ).mpr hκcap
  have he : N^(-2*α)*N^(-α) = N^(-3*α) := by
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hN.le (-2*α))
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_right hmargin (Real.rpow_nonneg hN.le (-4*α))
  rw [← Real.rpow_add hN] at hm
  have hexp : α + -4*α = -3*α := by ring
  rw [hexp] at hm
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- The previous original mass budgets and the seven-direction strip-share
ceiling hold eventually for every original path constant under its cap. -/
theorem eventually_group_mass_budgets {α τ : ℝ} (hα : 0 < α) (hτ : 23*α < τ) :
    ∀ᶠ N : ℝ in atTop,
      128*N^(-τ) ≤ N^(-23*α) ∧ 128 ≤ N^α ∧
      686*ENNReal.ofReal (N^(-20*α)) < 1 := by
  have hm := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
    128 (show -τ < -23*α by linarith)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hm,
    (tendsto_rpow_atTop hα).eventually_ge_atTop (128 : ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < 20*α)).eventually_ge_atTop (1372 : ℝ)]
    with N hN hm h128 h1372
  refine ⟨hm, h128, ?_⟩
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hh := mul_le_mul_of_nonneg_right h1372 (Real.rpow_nonneg hN0.le (-20*α))
  rw [← Real.rpow_add hN0] at hh
  rw [show 20*α + -20*α = 0 by ring, Real.rpow_zero] at hh
  have hreal : 686*N^(-20*α) < 1 := by nlinarith
  have hc := ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr hreal
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 686), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one] using hc

/-- Arbitrarily many original broad witnesses cost only a fixed multiplier
in the later positive-power cutoff. -/
theorem eventually_many_strip_share (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ N : ℝ in atTop,
      2*((n+1 : ℕ) : ENNReal)^3*ENNReal.ofReal (N^(-20*α)) < 1 := by
  have he := Submission.Obl.k4_fixed_budget_quadratic_recovery.eventually_const_mul_rpow_le
    (4*((n+1 : ℕ) : ℝ)^3) (show -20*α < (0 : ℝ) by linarith)
  filter_upwards [he] with N hN
  simp only [Real.rpow_zero] at hN
  have hreal : 2*((n+1 : ℕ) : ℝ)^3*N^(-20*α) < 1 := by nlinarith
  have hh := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hreal
  simpa (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one] using hh

end Submission.Obl.k4_profile_adapted_degree_reduction
