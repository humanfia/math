import Mathlib

open MeasureTheory

namespace Submission.Obl.br3_continuous_normal_strip_l2

/-- Fixed tangent localizer for the output interval. -/
def tangentBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

theorem tangentBump_abs_le_one (t : ℝ) : |tangentBump t| ≤ 1 := by
  rw [abs_of_nonneg tangentBump.nonneg]
  exact tangentBump.le_one

theorem tangentBump_one (t : ℝ) (ht : |t| ≤ 1) : tangentBump t = 1 := by
  apply tangentBump.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, tangentBump] using ht

theorem tangentBump_zero (t : ℝ) (ht : 2 ≤ |t|) : tangentBump t = 0 := by
  apply tangentBump.zero_of_le_dist
  simpa only [dist_zero_right, Real.norm_eq_abs, tangentBump] using ht

end Submission.Obl.br3_continuous_normal_strip_l2
