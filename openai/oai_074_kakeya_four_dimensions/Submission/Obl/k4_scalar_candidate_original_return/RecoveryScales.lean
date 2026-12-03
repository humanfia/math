import Submission.Obl.k4_scalar_candidate_original_return.Scales

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_candidate_original_return.ScaleControl

open Filter
open scoped Topology

/-- The displayed original exponent for a fixed polynomial path budget. -/
noncomputable def recoverySlack (a : ScaleControl) (C : ℝ) (p : ℕ) (k : ℕ) : ℝ :=
  Real.log (C * a.factor k ^ p) / Real.log (a.original k)

lemma original_rpow_recoverySlack (a : ScaleControl) {C : ℝ} (hC : 0 < C) (p k : ℕ) :
    a.original k ^ a.recoverySlack C p k = C * a.factor k ^ p := by
  rw [Real.rpow_def_of_pos (a.original_pos k), recoverySlack,
    mul_div_cancel₀ _ (a.log_original_pos k).ne']
  apply Real.exp_log
  have hfactor : 0 < a.factor k := by linarith [a.factor_ge_two k]
  positivity

lemma original_rpow_neg_recoverySlack (a : ScaleControl) {C : ℝ} (hC : 0 < C) (p k : ℕ) :
    a.original k ^ (-a.recoverySlack C p k) = (C * a.factor k ^ p)⁻¹ := by
  rw [Real.rpow_neg (a.original_pos k).le, a.original_rpow_recoverySlack hC]

lemma factor_loss_le_recoverySlack (a : ScaleControl) {C : ℝ} (hC : 1 ≤ C)
    {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    Real.log (a.factor k) / Real.log (a.original k) ≤ a.recoverySlack C p k := by
  have hfactor : 1 ≤ a.factor k := by linarith [a.factor_ge_two k]
  have hpow : a.factor k ≤ a.factor k ^ p := by
    simpa only [pow_one] using pow_le_pow_right₀ hfactor hp
  have hbound : a.factor k ≤ C * a.factor k ^ p := by
    calc
      _ ≤ a.factor k ^ p := hpow
      _ = 1 * a.factor k ^ p := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) _)
  apply div_le_div_of_nonneg_right _ (a.log_original_pos k).le
  exact Real.log_le_log (by linarith) hbound

/-- The actual original recovery error is eventually below half of every
fixed polynomial path-mass floor. -/
lemma eventually_original_error_le_recovery_floor (a : ScaleControl) {C : ℝ}
    (hC : 0 < C) (p : ℕ) :
    ∀ᶠ k in atTop, (a.original k)⁻¹ ≤ (2 * C * a.factor k ^ p)⁻¹ := by
  have hsmall : ∀ᶠ k in atTop, a.allowance k / a.original k < 1 := by
    simpa only [pow_one] using
      (tendsto_order.1 (a.allowance_pow_original_error_tends 1)).2 1 zero_lt_one
  filter_upwards [a.eventually_factor_power_le_allowance (2 * C) p, hsmall] with k hk hs
  have hbound : 2 * C * a.factor k ^ p ≤ a.original k :=
    hk.trans ((div_lt_one (a.original_pos k)).mp hs).le
  have hfactor : 0 < a.factor k := by linarith [a.factor_ge_two k]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hbound

/-- The displayed recovered exponent pays only the actual fixed path power,
with the required original logarithm included in its final allowance. -/
lemma eventually_recovery_budget (a : ScaleControl) {C : ℝ} (hC : 0 < C) (p : ℕ) :
    ∀ᶠ k in atTop, a.original k ^ a.recoverySlack C p k ≤
      C * (a.factor k * Real.log (a.original k)) ^ p := by
  filter_upwards [a.original_tends.eventually (eventually_ge_atTop (Real.exp 1))] with k hk
  rw [a.original_rpow_recoverySlack hC]
  have hlog : 1 ≤ Real.log (a.original k) := by
    have h := Real.log_le_log (Real.exp_pos 1) hk
    simpa only [Real.log_exp] using h
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by linarith [a.factor_ge_two k])
  have hfactor : 0 ≤ a.factor k := by linarith [a.factor_ge_two k]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog hfactor

end Submission.Obl.k4_scalar_candidate_original_return.ScaleControl
