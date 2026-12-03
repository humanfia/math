-- Adapted from session x0334, branch o088/x0334 (PSP/Geometry.lean),
-- same LOT tree, shared partial proof of o124.
import Mathlib

set_option autoImplicit false

/-!
# Strips, cells and bins

For a direction `w ∈ [0,1]` the projection is `x₁ - w x₀`.  Coarse bins have mesh `r`, fine
bins mesh `δ = r²`, and cells are the `r`-grid squares.  These are the elementary facts
relating them: a fine bin meets at most two coarse strips; a cell meets at most three
coarse strips; for directions within `r`, a fine bin of one meets at most four coarse strips
of the other.
-/

namespace Submission.Obl.br3_rw_local_strip_abc_exclusion

/-- A fine bin of a projection lies in one of two consecutive coarse bins. -/
theorem coarse_of_fine {r t : ℝ} (hr : 0 < r) (hr1 : r < 1) {n : ℤ}
    (hn : ⌊t / (r * r)⌋ = n) : ⌊t / r⌋ = ⌊(n : ℝ) * r⌋ ∨ ⌊t / r⌋ = ⌊(n : ℝ) * r⌋ + 1 := by
  have h1 := Int.floor_le (t / (r * r))
  have h2 := Int.lt_floor_add_one (t / (r * r))
  rw [hn] at h1 h2
  have e : t / r = t / (r * r) * r := by field_simp
  have hlo : (n : ℝ) * r ≤ t / r := by rw [e]; exact mul_le_mul_of_nonneg_right h1 hr.le
  have hhi : t / r < (n : ℝ) * r + 1 := by
    rw [e]
    have := mul_lt_mul_of_pos_right h2 hr
    nlinarith
  have hA : ⌊(n : ℝ) * r⌋ ≤ ⌊t / r⌋ := Int.floor_le_floor hlo
  have hB : ⌊t / r⌋ ≤ ⌊(n : ℝ) * r⌋ + 1 := by
    have := Int.floor_le_floor hhi.le
    rwa [Int.floor_add_one] at this
  omega

/-- The coarse bins of the points of one `r`-cell take at most three consecutive values. -/
theorem coarse_of_cell {r w x₀ x₁ : ℝ} (hr : 0 < r) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {c₀ c₁ : ℤ}
    (h0 : ⌊x₀ / r⌋ = c₀) (h1 : ⌊x₁ / r⌋ = c₁) :
    ⌊(c₁ : ℝ) - w * c₀⌋ - 1 ≤ ⌊(x₁ - w * x₀) / r⌋ ∧
      ⌊(x₁ - w * x₀) / r⌋ ≤ ⌊(c₁ : ℝ) - w * c₀⌋ + 1 := by
  have a1 := Int.floor_le (x₀ / r)
  have a2 := Int.lt_floor_add_one (x₀ / r)
  have b1 := Int.floor_le (x₁ / r)
  have b2 := Int.lt_floor_add_one (x₁ / r)
  rw [h0] at a1 a2
  rw [h1] at b1 b2
  have e : (x₁ - w * x₀) / r = x₁ / r - w * (x₀ / r) := by field_simp
  have hlo : (c₁ : ℝ) - w * c₀ - 1 ≤ (x₁ - w * x₀) / r := by
    rw [e]; nlinarith
  have hhi : (x₁ - w * x₀) / r ≤ (c₁ : ℝ) - w * c₀ + 1 := by
    rw [e]; nlinarith
  constructor
  · have := Int.floor_le_floor hlo
    rwa [Int.floor_sub_one] at this
  · have := Int.floor_le_floor hhi
    rwa [Int.floor_add_one] at this

/-- For directions within `r`, a fine bin of one projection meets at most four coarse bins of
the other. -/
theorem coarse_of_fine_near {r w w' x₀ x₁ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1) (hww : |w' - w| ≤ r) {n : ℤ}
    (hn : ⌊(x₁ - w' * x₀) / (r * r)⌋ = n) :
    ⌊(n : ℝ) * r⌋ - 1 ≤ ⌊(x₁ - w * x₀) / r⌋ ∧
      ⌊(x₁ - w * x₀) / r⌋ ≤ ⌊(n : ℝ) * r⌋ + 2 := by
  have h1 := Int.floor_le ((x₁ - w' * x₀) / (r * r))
  have h2 := Int.lt_floor_add_one ((x₁ - w' * x₀) / (r * r))
  rw [hn] at h1 h2
  have hrr : 0 < r * r := mul_pos hr hr
  have e' : x₁ - w' * x₀ = (x₁ - w' * x₀) / (r * r) * (r * r) := by field_simp
  have hp1 : (n : ℝ) * (r * r) ≤ x₁ - w' * x₀ := by
    rw [e']; exact mul_le_mul_of_nonneg_right h1 hrr.le
  have hp2 : x₁ - w' * x₀ < ((n : ℝ) + 1) * (r * r) := by
    rw [e']; exact mul_lt_mul_of_pos_right h2 hrr
  have hdiff : |(w' - w) * x₀| ≤ r := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc |w' - w| * x₀ ≤ r * 1 := mul_le_mul hww hx1 hx0 hr.le
      _ = r := mul_one r
  rw [abs_le] at hdiff
  have e : (x₁ - w * x₀) = (x₁ - w' * x₀) + (w' - w) * x₀ := by ring
  have hlo : (n : ℝ) * r - 1 ≤ (x₁ - w * x₀) / r := by
    rw [le_div_iff₀ hr, e]; nlinarith
  have hhi : (x₁ - w * x₀) / r ≤ (n : ℝ) * r + 2 := by
    rw [div_le_iff₀ hr, e]; nlinarith
  constructor
  · have := Int.floor_le_floor hlo
    rwa [Int.floor_sub_one] at this
  · have := Int.floor_le_floor hhi
    rwa [Int.floor_add_ofNat] at this

/-- Inside a coarse strip, the normalized offset lies in `[0,1)`. -/
theorem strip_offset_mem {r t : ℝ} (hr : 0 < r) {j : ℤ} (hj : ⌊t / r⌋ = j) :
    0 ≤ (t - j * r) / r ∧ (t - j * r) / r < 1 := by
  have h1 := Int.floor_le (t / r)
  have h2 := Int.lt_floor_add_one (t / r)
  rw [hj] at h1 h2
  have e : (t - j * r) / r = t / r - j := by field_simp
  rw [e]
  constructor <;> linarith

end Submission.Obl.br3_rw_local_strip_abc_exclusion
