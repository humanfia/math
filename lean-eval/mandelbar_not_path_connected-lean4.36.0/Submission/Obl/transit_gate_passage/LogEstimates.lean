import Submission.Port.RealIrreducible
import Mathlib

/-!
# Uniform estimates for two nearby logarithmic singularities

Estimating each weighted logarithm separately loses a factor `1 / ‖s - t‖`.
The divided difference cancels that factor. These estimates remain uniform as
the two singularities coalesce.
-/

open Complex Metric

namespace Submission.Obl.transit_gate_passage

theorem slitPlane_one_add_of_norm_le_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    1 + z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.add_re, Complex.one_re]
  have := Complex.abs_re_le_norm z
  have := (abs_le.mp this).1
  linarith

private theorem norm_one_add_lower {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-z)
  simp only [norm_one, norm_neg, sub_neg_eq_add] at h
  linarith

/-- The quadratic Taylor remainder of the logarithm on the half unit disc. -/
theorem norm_log_one_add_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz (by norm_num))
  apply h.trans
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by linarith : 0 < (1 - ‖z‖) * 2)]
  nlinarith [sq_nonneg ‖z‖]

/-- The first remainder has derivative bounded by `2 r` on the radius `r` disc. -/
theorem norm_log_remainder_sub_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(Complex.log (1 + x) - x) - (Complex.log (1 + y) - y)‖ ≤
      2 * r * ‖x - y‖ := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) r,
      HasDerivAt (fun z : ℂ => Complex.log (1 + z) - z)
        (-z / (1 + z)) z := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 2 := (by simpa using hz : ‖z‖ ≤ r).trans hr'
    have hne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_add_of_norm_le_half hz')
    convert (((hasDerivAt_id' z).const_add 1).clog
      (slitPlane_one_add_of_norm_le_half hz')).sub (hasDerivAt_id' z) using 1
    field_simp
    ring
  have hb : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun z : ℂ => Complex.log (1 + z) - z) z‖ ≤ 2 * r := by
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa using hz
    have hlo := norm_one_add_lower (hz'.trans hr')
    rw [(hd z hz).deriv, norm_div, norm_neg, div_le_iff₀ (by linarith : 0 < ‖1 + z‖)]
    nlinarith
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (fun z hz => (hd z hz).differentiableAt) hb
    (by simpa using hy) (by simpa using hx)

/-- The cubic remainder has derivative bounded by `2 r²`. -/
theorem norm_log_cubic_remainder_sub_le {r : ℝ} (_hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(Complex.log (1 + x) - x + x ^ 2 / 2) -
      (Complex.log (1 + y) - y + y ^ 2 / 2)‖ ≤ 2 * r ^ 2 * ‖x - y‖ := by
  have hd : ∀ z ∈ closedBall (0 : ℂ) r,
      HasDerivAt (fun z : ℂ => Complex.log (1 + z) - z + z ^ 2 / 2)
        (z ^ 2 / (1 + z)) z := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 / 2 := (by simpa using hz : ‖z‖ ≤ r).trans hr'
    have hne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_add_of_norm_le_half hz')
    convert ((((hasDerivAt_id' z).const_add 1).clog
      (slitPlane_one_add_of_norm_le_half hz')).sub (hasDerivAt_id' z)).add
        (((hasDerivAt_id' z).pow 2).div_const 2) using 1
    field_simp
    ring
  have hb : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun z : ℂ => Complex.log (1 + z) - z + z ^ 2 / 2) z‖ ≤ 2 * r ^ 2 := by
    intro z hz
    have hz' : ‖z‖ ≤ r := by simpa using hz
    have hlo := norm_one_add_lower (hz'.trans hr')
    rw [(hd z hz).deriv, norm_div, norm_pow, div_le_iff₀ (by linarith : 0 < ‖1 + z‖)]
    have hs : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz' 2
    nlinarith [sq_nonneg r]
  exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (fun z hz => (hd z hz).differentiableAt) hb
    (by simpa using hy) (by simpa using hx)

/-- A uniform bound for the divided difference of the principal logarithm. -/
theorem norm_log_divided_difference_le {x y : ℂ} (hx : ‖x‖ ≤ 1 / 2)
    (hy : ‖y‖ ≤ 1 / 2) (hxy : x ≠ y) :
    ‖(Complex.log (1 + x) - Complex.log (1 + y)) / (x - y)‖ ≤ 2 := by
  have hd := norm_log_remainder_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hx hy
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [norm_div, div_le_iff₀ hn]
  calc ‖Complex.log (1 + x) - Complex.log (1 + y)‖
      = ‖((Complex.log (1 + x) - x) - (Complex.log (1 + y) - y)) + (x - y)‖ := by
        congr 1; ring
    _ ≤ ‖(Complex.log (1 + x) - x) - (Complex.log (1 + y) - y)‖ + ‖x - y‖ := norm_add_le _ _
    _ ≤ 2 * ‖x - y‖ := by linarith

/-- The `1/2` residue corrections cancel the linear error. -/
theorem norm_corrected_log_divided_difference_sub_one_le {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) {x y : ℂ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxy : x ≠ y) :
    ‖(Complex.log (1 + x) - Complex.log (1 + y)) / (x - y) +
      (Complex.log (1 + x) + Complex.log (1 + y)) / 2 - 1‖ ≤ 3 * r ^ 2 := by
  have hne := sub_ne_zero.mpr hxy
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
  have h₃ := norm_log_cubic_remainder_sub_le hr hr' hx hy
  have h₁ := norm_log_one_add_sub_le (hx.trans hr')
  have h₂ := norm_log_one_add_sub_le (hy.trans hr')
  have hsx : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hsy : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hid : (Complex.log (1 + x) - Complex.log (1 + y)) / (x - y) +
      (Complex.log (1 + x) + Complex.log (1 + y)) / 2 - 1 =
      ((Complex.log (1 + x) - x + x ^ 2 / 2) -
        (Complex.log (1 + y) - y + y ^ 2 / 2)) / (x - y) +
      ((Complex.log (1 + x) - x) + (Complex.log (1 + y) - y)) / 2 := by
    field_simp
    ring
  rw [hid]
  calc _ ≤ ‖((Complex.log (1 + x) - x + x ^ 2 / 2) -
        (Complex.log (1 + y) - y + y ^ 2 / 2)) / (x - y)‖ +
      ‖((Complex.log (1 + x) - x) + (Complex.log (1 + y) - y)) / 2‖ := norm_add_le _ _
    _ ≤ 2 * r ^ 2 + r ^ 2 := by
      apply add_le_add
      · rw [norm_div, div_le_iff₀ hn]
        exact h₃
      · rw [norm_div]
        norm_num
        have ht := norm_add_le (Complex.log (1 + x) - x) (Complex.log (1 + y) - y)
        linarith
    _ = 3 * r ^ 2 := by ring

/-- The cross term from the variation of the analytic unit is also quadratic. -/
theorem norm_cross_log_divided_difference_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    {x y : ℂ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxy : x ≠ y) :
    ‖(x * Complex.log (1 + y) - y * Complex.log (1 + x)) / (x - y)‖ ≤ 3 * r ^ 2 := by
  have hne := sub_ne_zero.mpr hxy
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
  have hd := norm_log_remainder_sub_le hr hr' hx hy
  have h₁ := norm_log_one_add_sub_le (hx.trans hr')
  have hsx : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hid : (x * Complex.log (1 + y) - y * Complex.log (1 + x)) / (x - y) =
      Complex.log (1 + x) - x - x *
        (((Complex.log (1 + x) - x) - (Complex.log (1 + y) - y)) / (x - y)) := by
    field_simp
    ring
  rw [hid]
  calc _ ≤ ‖Complex.log (1 + x) - x‖ +
      ‖x * (((Complex.log (1 + x) - x) - (Complex.log (1 + y) - y)) / (x - y))‖ :=
        norm_sub_le _ _
    _ ≤ r ^ 2 + r * (2 * r) := by
      apply add_le_add (h₁.trans hsx)
      rw [norm_mul]
      apply mul_le_mul hx _ (norm_nonneg _) hr
      rw [norm_div, div_le_iff₀ hn]
      exact hd
    _ = 3 * r ^ 2 := by ring

end Submission.Obl.transit_gate_passage
