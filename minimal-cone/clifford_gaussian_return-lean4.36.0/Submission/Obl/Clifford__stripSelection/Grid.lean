import Submission.Lib.CliffordStripTrials
import Submission.Lib.CliffordMax.Collar

/-! # Density of the strip grids, including all three outer edges -/

open Filter
open scoped Topology
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordPolynomial (error)
open Submission.Lib.CliffordMax (err_lim)

namespace Submission.Obl.Clifford__stripSelection

/-- Choose the row by rounding nr and (n+1)(z+1) down.
The radial offset ensures the point never lies on the tip. -/
theorem grid_point (n : ℕ) {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    ∃ i : Row n, dist (radius i, angle i) (r,z) ≤ error n := by
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn' : 0 < (n : ℝ) + 1 := by positivity
  have hrn : (n : ℝ) * r ≤ n := mul_le_of_le_one_right hn hr'
  have hzn : ((n : ℝ) + 1) * (z + 1) ≤ ((2*n + 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  let i : Row n := (⟨_, Nat.lt_succ_of_le (Nat.floor_le_of_le hrn)⟩,
    ⟨_, Nat.lt_succ_of_le (Nat.floor_le_of_le hzn)⟩)
  refine ⟨i, ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le, radius, angle, i, error]
  have h₁ := Nat.floor_le (mul_nonneg hn hr.le)
  have h₂ := Nat.lt_floor_add_one ((n : ℝ) * r)
  have h₃ := Nat.floor_le (mul_nonneg hn'.le (show 0 ≤ z + 1 by linarith))
  have h₄ := Nat.lt_floor_add_one (((n : ℝ) + 1) * (z + 1))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> field_simp <;> linarith

theorem grid_limit {L : Filter ℕ} {d : ℕ → ℕ} (hd : Tendsto d L atTop)
    {r z : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ 1) :
    ∃ i : ∀ k, Row (d k), Tendsto (fun k => (radius (i k), angle (i k))) L (𝓝 (r,z)) := by
  choose i hi using fun k => grid_point (d k) hr hr' hz
  exact ⟨i, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun k => dist_nonneg) hi (err_lim.comp hd))⟩

end Submission.Obl.Clifford__stripSelection
