import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_raw_localized_native_systems.C

open Filter

/-- Small relative errors preserve a quarter of the squared source coverage,
leaving room for both the final omission and the requested retained mass. -/
theorem sample_mass_budget_of_products {κ E Y a b c : ℝ} (hκ : 0 < κ)
    (hE : 2 * κ * E ≤ 1) (hY : 128 * κ ^ 2 * Y ≤ 1)
    (ha : 64 * κ ^ 2 * a ≤ 1) (hb : 64 * κ ^ 2 * b ≤ 1)
    (hc : 64 * κ ^ 2 * c ≤ 1) :
    c ≤ (κ⁻¹ - E) ^ 2 / 4 - 2 * Y - a - b := by
  have hEhalf : E ≤ κ⁻¹ / 2 := by
    calc
      E ≤ 1 / (2 * κ) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hE])
      _ = κ⁻¹ / 2 := by field_simp
  have hYsmall : 2 * Y ≤ 1 / (64 * κ ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hY])
  have hasmall : a ≤ 1 / (64 * κ ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [ha])
  have hbsmall : b ≤ 1 / (64 * κ ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hb])
  have hcsmall : c ≤ 1 / (64 * κ ^ 2) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hc])
  have hsum : 2 * Y + a + b + c ≤ κ⁻¹ ^ 2 / 16 := by
    have heq : 4 * (1 / (64 * κ ^ 2)) = κ⁻¹ ^ 2 / 16 := by field_simp <;> norm_num
    linarith only [hYsmall, hasmall, hbsmall, hcsmall, heq]
  have hgap : κ⁻¹ / 2 ≤ κ⁻¹ - E := by linarith only [hEhalf]
  have hsquare := pow_le_pow_left₀ (show 0 ≤ κ⁻¹ / 2 by positivity) hgap 2
  nlinarith only [hsum, hsquare]

/-- Each fixed positive requested loss is paid on a late enough part of the
same source sequence, once the extraction and angular errors are power-small. -/
theorem eventually_sample_mass_budget {N κ E Y : ℕ → ℝ}
    (hN : ∀ n, 1 ≤ N n) (hNt : Tendsto N atTop atTop) (hκ : ∀ n, 1 ≤ κ n)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, κ n ≤ N n ^ ε)
    {cE cY a₀ χ loss : ℝ} (hcE : 0 < cE) (hcY : 0 < cY)
    (ha₀ : 0 < a₀) (hχ : 0 < χ) (hloss : 0 < loss)
    (hE : ∀ᶠ n in atTop, E n ≤ N n ^ (-cE))
    (hY : ∀ᶠ n in atTop, Y n ≤ N n ^ (-cY)) :
    ∀ᶠ n in atTop, N n ^ (-loss) ≤ ((κ n)⁻¹ - E n) ^ 2 / 4 -
      2 * Y n - N n ^ (-a₀) - N n ^ (-χ) := by
  have hEbudget := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 1 (show -cE < 0 by linarith) (show (0 : ℝ) ≤ 2 by norm_num)
  have hYbudget := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 2 (show -cY < 0 by linarith) (show (0 : ℝ) ≤ 128 by norm_num)
  have habudget := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 2 (show -a₀ < 0 by linarith) (show (0 : ℝ) ≤ 64 by norm_num)
  have hχbudget := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 2 (show -χ < 0 by linarith) (show (0 : ℝ) ≤ 64 by norm_num)
  have hlbudget := k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    hN hNt hκ hsub 2 (show -loss < 0 by linarith) (show (0 : ℝ) ≤ 64 by norm_num)
  filter_upwards [hE, hY, hEbudget, hYbudget, habudget, hχbudget, hlbudget]
    with n hnE hnY hnEbudget hnYbudget hnabudget hnχbudget hnlbudget
  simp only [pow_one, Real.rpow_zero] at hnEbudget hnYbudget hnabudget hnχbudget hnlbudget
  have hκ0 : 0 < κ n := by linarith [hκ n]
  apply sample_mass_budget_of_products hκ0
    (le_trans ?_ hnEbudget.le) (le_trans ?_ hnYbudget.le)
    hnabudget.le hnχbudget.le hnlbudget.le
  · exact mul_le_mul_of_nonneg_left hnE (by positivity)
  · exact mul_le_mul_of_nonneg_left hnY (by positivity)

end Submission.Obl.k4_raw_localized_native_systems.C
