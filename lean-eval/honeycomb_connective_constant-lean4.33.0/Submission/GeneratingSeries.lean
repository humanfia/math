import Submission.Helpers

open Filter Topology

namespace Submission.GeneratingSeries

noncomputable def seriesTerm (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  a n * x ^ n


theorem seriesTerm_nonneg {a : ℕ → ℝ} (a_nonneg : ∀ n, 0 ≤ a n)
    {x : ℝ} (x_nonneg : 0 ≤ x) (n : ℕ) :
    0 ≤ seriesTerm a x n := by
  unfold seriesTerm
  exact mul_nonneg (a_nonneg n) (pow_nonneg x_nonneg n)


theorem eventually_seriesTerm_root_eq {a : ℕ → ℝ} (a_nonneg : ∀ n, 0 ≤ a n)
    {x : ℝ} (x_nonneg : 0 ≤ x) :
    ∀ᶠ n : ℕ in atTop,
      (seriesTerm a x n) ^ (1 / n : ℝ) = a n ^ (1 / n : ℝ) * x := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n n_pos
  unfold seriesTerm
  rw [Real.mul_rpow (a_nonneg n) (pow_nonneg x_nonneg n)]
  rw [one_div]
  rw [Real.pow_rpow_inv_natCast x_nonneg n_pos.ne']


theorem tendsto_seriesTerm_root {a : ℕ → ℝ} (a_nonneg : ∀ n, 0 ≤ a n)
    {μ x : ℝ} (x_nonneg : 0 ≤ x)
    (rootLimit : Tendsto (fun n ↦ a n ^ (1 / n : ℝ)) atTop (nhds μ)) :
    Tendsto (fun n ↦ (seriesTerm a x n) ^ (1 / n : ℝ)) atTop (nhds (μ * x)) := by
  exact (rootLimit.mul_const x).congr'
    (Filter.EventuallyEq.symm (eventually_seriesTerm_root_eq a_nonneg x_nonneg))


theorem summable_seriesTerm_of_lt_inv {a : ℕ → ℝ} (a_nonneg : ∀ n, 0 ≤ a n)
    {μ x : ℝ} (μ_pos : 0 < μ) (x_nonneg : 0 ≤ x) (x_lt : x < μ⁻¹)
    (rootLimit : Tendsto (fun n ↦ a n ^ (1 / n : ℝ)) atTop (nhds μ)) :
    Summable (seriesTerm a x) := by
  have product_lt_one : μ * x < 1 := by
    have := (lt_inv_mul_iff₀ μ_pos : x < μ⁻¹ * 1 ↔ μ * x < 1)
    exact this.mp (by simpa using x_lt)
  let ratio := (μ * x + 1) / 2
  have product_lt_ratio : μ * x < ratio := by
    dsimp [ratio]
    linarith
  have ratio_lt_one : ratio < 1 := by
    dsimp [ratio]
    linarith
  have ratio_nonneg : 0 ≤ ratio := by
    dsimp [ratio]
    positivity
  have termRootLimit := tendsto_seriesTerm_root a_nonneg x_nonneg rootLimit
  have eventuallyRootLt :
      ∀ᶠ n : ℕ in atTop, (seriesTerm a x n) ^ (1 / n : ℝ) < ratio :=
    termRootLimit.eventually_lt_const product_lt_ratio
  have eventuallyBound : ∀ᶠ n : ℕ in atTop, seriesTerm a x n ≤ ratio ^ n := by
    filter_upwards [eventuallyRootLt, eventually_gt_atTop (0 : ℕ)] with n rootLt n_pos
    have rootLe : (seriesTerm a x n) ^ ((n : ℝ)⁻¹) ≤ ratio := by
      simpa [one_div] using rootLt.le
    have bound := (Real.rpow_inv_le_iff_of_pos
      (seriesTerm_nonneg a_nonneg x_nonneg n) ratio_nonneg (by positivity : 0 < (n : ℝ))).mp rootLe
    simpa using bound
  apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one ratio_nonneg ratio_lt_one)
  filter_upwards [eventuallyBound] with n bound
  rw [Real.norm_eq_abs, abs_of_nonneg (seriesTerm_nonneg a_nonneg x_nonneg n)]
  exact bound


theorem not_summable_seriesTerm_of_inv_lt {a : ℕ → ℝ} (a_nonneg : ∀ n, 0 ≤ a n)
    {μ x : ℝ} (μ_pos : 0 < μ) (inv_lt_x : μ⁻¹ < x)
    (rootLimit : Tendsto (fun n ↦ a n ^ (1 / n : ℝ)) atTop (nhds μ)) :
    ¬Summable (seriesTerm a x) := by
  have x_pos : 0 < x := (inv_pos.mpr μ_pos).trans inv_lt_x
  have one_lt_product : 1 < μ * x := by
    exact (inv_lt_iff_one_lt_mul₀' μ_pos).mp inv_lt_x
  let ratio := (1 + μ * x) / 2
  have one_lt_ratio : 1 < ratio := by
    dsimp [ratio]
    linarith
  have ratio_lt_product : ratio < μ * x := by
    dsimp [ratio]
    linarith
  have ratio_nonneg : 0 ≤ ratio := one_lt_ratio.le.trans' zero_le_one
  have termRootLimit := tendsto_seriesTerm_root a_nonneg x_pos.le rootLimit
  have eventuallyRatioLt :
      ∀ᶠ n : ℕ in atTop, ratio < (seriesTerm a x n) ^ (1 / n : ℝ) :=
    termRootLimit.eventually_const_lt ratio_lt_product
  have eventuallyOneLe : ∀ᶠ n : ℕ in atTop, 1 ≤ seriesTerm a x n := by
    filter_upwards [eventuallyRatioLt, eventually_gt_atTop (0 : ℕ)] with n ratioLt n_pos
    have ratioLe : ratio ≤ (seriesTerm a x n) ^ ((n : ℝ)⁻¹) := by
      simpa [one_div] using ratioLt.le
    have bound := (Real.le_rpow_inv_iff_of_pos ratio_nonneg
      (seriesTerm_nonneg a_nonneg x_pos.le n) (by positivity : 0 < (n : ℝ))).mp ratioLe
    have oneLePow : (1 : ℝ) ≤ ratio ^ (n : ℝ) :=
      Real.one_le_rpow one_lt_ratio.le (by positivity)
    exact oneLePow.trans (by simpa using bound)
  intro termSummable
  have eventuallyLtOne : ∀ᶠ n : ℕ in atTop, seriesTerm a x n < 1 :=
    termSummable.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)
  have eventuallyFalse : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [eventuallyOneLe, eventuallyLtOne] with n oneLe ltOne
    exact (not_lt_of_ge oneLe) ltOne
  rcases eventuallyFalse.exists with ⟨_, contradiction⟩
  exact contradiction

end Submission.GeneratingSeries
