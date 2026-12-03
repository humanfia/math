import Mathlib
import Submission.Obl.k4_scalar_marked_coefficient_smoothing.Growth

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_graph_residual_discovery

open Filter
open scoped ENNReal
open Submission.Obl.k4_scalar_marked_coefficient_smoothing
open Submission.Obl.k4_profile_density_bounds

/-- A fixed small power floor is eventually affordable after the first
finite row choice, whose entire cost is an original subpower factor. -/
theorem eventually_original_source_power_floor {N Hg F : ℕ → ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hHg : Subpower N Hg) (hF : Subpower N F) {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal (2 * N k ^ (-σ)) * ENNReal.ofReal (F k) ≤
        ENNReal.ofReal (δ / (2 * Hg k)) := by
  let U : ℕ → ℝ := fun k => max (Hg k) (F k)
  have hU : Subpower N U := subpower_max hHg hF
  filter_upwards [eventually_subpower_mul_rpow_lt hN hNt hU.1 hU.2 2
    (a := -σ) (b := 0) (by linarith) (A := 4 / δ) (by positivity)] with k hk
  have hHgpos : 0 < Hg k := zero_lt_one.trans_le (hHg.1 k)
  have hU0 : 0 ≤ U k := zero_le_one.trans (hU.1 k)
  have hprod : Hg k * F k ≤ U k ^ 2 := by
    simpa only [pow_two] using mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (zero_le_one.trans (hF.1 k)) hU0
  have hNk : 0 ≤ N k ^ (-σ) := Real.rpow_nonneg (zero_le_one.trans (hN k)) _
  have hnorm : (4 * U k ^ 2 * N k ^ (-σ)) / δ < 1 := by
    have hid : (4 * U k ^ 2 * N k ^ (-σ)) / δ = (4 / δ) * U k ^ 2 * N k ^ (-σ) := by ring
    rw [hid]
    simpa only [Real.rpow_zero] using hk
  have hsmall : 4 * U k ^ 2 * N k ^ (-σ) < δ := (div_lt_one hδ).mp hnorm
  have hreal : (2 * N k ^ (-σ)) * F k ≤ δ / (2 * Hg k) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Hg k)).mpr
    have hp := mul_le_mul_of_nonneg_right hprod hNk
    nlinarith only [hp, hsmall]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * N k ^ (-σ))]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Angular anti-concentration pays for a power cutoff whenever its fixed
separation exponent has a strict surplus over that cutoff. -/
theorem eventually_original_angular_power_budget {N Hg K : ℕ → ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hHg : Subpower N Hg) (hK : Subpower N K) {ω S τ : ℝ}
    (hgap : ω < S * τ) :
    ∀ᶠ k in atTop,
      5 * (ENNReal.ofReal (Hg k) / ENNReal.ofReal (N k ^ (-ω))) *
        ENNReal.ofReal (K k * N k ^ (-S * τ)) ≤ 1 / 2 := by
  let U : ℕ → ℝ := fun k => max (Hg k) (K k)
  have hU : Subpower N U := subpower_max hHg hK
  filter_upwards [eventually_subpower_mul_rpow_lt hN hNt hU.1 hU.2 2
    (a := ω - S * τ) (b := 0) (by linarith) (A := 10) (by norm_num)] with k hk
  have hNp : 0 < N k := zero_lt_one.trans_le (hN k)
  have hHg0 : 0 ≤ Hg k := zero_le_one.trans (hHg.1 k)
  have hK0 : 0 ≤ K k := zero_le_one.trans (hK.1 k)
  have hU0 : 0 ≤ U k := zero_le_one.trans (hU.1 k)
  have hprod : Hg k * K k ≤ U k ^ 2 := by
    simpa only [pow_two] using mul_le_mul (le_max_left _ _) (le_max_right _ _) hK0 hU0
  have hpow : (N k ^ (-ω))⁻¹ * N k ^ (-S * τ) = N k ^ (ω - S * τ) := by
    rw [Real.rpow_neg hNp.le, inv_inv, ← Real.rpow_add hNp]
    congr 1
    ring
  have hreal : 5 * (Hg k / N k ^ (-ω)) * (K k * N k ^ (-S * τ)) ≤ (1 : ℝ) / 2 := by
    have hnorm : 10 * U k ^ 2 * N k ^ (ω - S * τ) < 1 := by
      simpa only [Real.rpow_zero] using hk
    have hp := mul_le_mul_of_nonneg_right hprod
      (Real.rpow_nonneg hNp.le (ω - S * τ))
    have heq : 5 * (Hg k / N k ^ (-ω)) * (K k * N k ^ (-S * τ)) =
        5 * (Hg k * K k) * N k ^ (ω - S * τ) := by
      rw [← hpow, div_eq_mul_inv]
      ring
    rw [heq]
    nlinarith only [hp, hnorm]
  calc
    _ = ENNReal.ofReal (5 * (Hg k / N k ^ (-ω)) * (K k * N k ^ (-S * τ))) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 5 * (Hg k / N k ^ (-ω))),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
        ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hNp _)]
      norm_num
    _ ≤ ENNReal.ofReal ((1 : ℝ) / 2) := ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Submission.Obl.k4_scalar_graph_residual_discovery
