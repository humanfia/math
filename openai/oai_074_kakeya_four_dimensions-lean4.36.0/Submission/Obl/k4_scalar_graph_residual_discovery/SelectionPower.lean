import Submission.Obl.k4_scalar_graph_residual_discovery.DiscoveryPowerBudgets

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_graph_residual_discovery

open Filter
open scoped ENNReal
open Submission.Obl.k4_scalar_marked_coefficient_smoothing

/-- The entire second common-choice product has the raw exponent obtained
before any second-grid interpolation. Rounding and its finite length use
only original subpower costs. -/
theorem eventually_discovery_selection_power {N H Hg : ℕ → ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hH : Subpower N H) (hHg : Subpower N Hg) {ω β : ℝ}
    (hω : 0 ≤ ω) (C J₁ J₂ : ℕ)
    (hgap : (3 * ω + 2 / (J₁ : ℝ)) * (C * J₂ + 1 : ℕ) < β) :
    ∀ᶠ k in atTop,
      ((4 : ℝ≥0∞) ^ 3 *
        (discoveryListBudget (N k) (H k) (Hg k) (N k ^ (-ω)) J₁ : ℝ≥0∞)) ^ (C * J₂ + 1) ≤
          ENNReal.ofReal (N k ^ β) := by
  let U : ℕ → ℝ := fun k => max (H k) (Hg k)
  let e : ℝ := 3 * ω + 2 / (J₁ : ℝ)
  let F : ℕ → ℝ := fun k => discoveryListFormula (N k) (H k) (Hg k) (N k ^ (-ω)) J₁ + 1
  let P : ℕ → ℝ := fun k => 30000001 * U k ^ 10
  have hU : Subpower N U := subpower_max hH hHg
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hP : Subpower N P := subpower_polynomial hN hNt hU (by norm_num) 10
  have hF (k : ℕ) : 0 ≤ F k := by
    have hNp : 0 < N k := zero_lt_one.trans_le (hN k)
    have hf := discovery_list_formula_nonneg hNp (zero_le_one.trans (hH.1 k))
      (zero_le_one.trans (hHg.1 k)) (Real.rpow_nonneg hNp.le (-ω)) J₁
    dsimp only [F]
    linarith
  have hbound (k : ℕ) : F k ≤ P k * N k ^ e := by
    have hNp : 0 < N k := zero_lt_one.trans_le (hN k)
    have hf := DiscoveryPowerSchedule.list_formula_monomial (hN k) (hH.1 k) (hHg.1 k)
      (hU.1 k) (le_max_left _ _) (le_max_right _ _) hω J₁
    have hU0 : 0 ≤ U k := zero_le_one.trans (hU.1 k)
    have hu : 1 ≤ U k ^ 10 := one_le_pow₀ (hU.1 k)
    have hn : 1 ≤ N k ^ e := Real.one_le_rpow (hN k) he
    have hprod : 1 ≤ U k ^ 10 * N k ^ e := by
      have hh := mul_le_mul hu hn zero_le_one (pow_nonneg hU0 10)
      simpa only [one_mul] using hh
    change discoveryListFormula (N k) (H k) (Hg k) (N k ^ (-ω)) J₁ ≤
      30000000 * U k ^ 10 * N k ^ e at hf
    dsimp only [F, P]
    nlinarith only [hf, hprod]
  have hproduct := DiscoveryGrowth.eventually_ceil_selection_cost_le_ennreal hN hNt hP
    (Finset.range (C * J₂ + 1)) (fun _ k => F k)
    (C := (4 : ℕ) ^ 3) (a := e) (b := β) (by norm_num) he
    (by simpa only [Finset.card_range, e] using hgap)
    (fun _ _ => Eventually.of_forall hF) (fun _ _ => Eventually.of_forall hbound)
  filter_upwards [hproduct] with k hk
  simpa only [Finset.prod_const, Finset.card_range, F, discoveryListBudget,
    Nat.cast_pow, Nat.cast_ofNat] using hk

end Submission.Obl.k4_scalar_graph_residual_discovery
