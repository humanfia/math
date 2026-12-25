import Mathlib

/-! Adapted from: here:o033 -/

namespace Submission.Lib.IHarmRescaling

open Filter
open scoped Topology

/-- The relative-scale hypothesis implies that the physical radii vanish. -/
lemma tendsto_radii_zero {E : Type*} [NormedAddCommGroup E]
    {z : ℕ → E} {r : ℕ → ℝ}
    (hz : ∀ i, ‖z i‖ < 3 / 4) (hr : ∀ i, 0 < r i)
    (hrel : Tendsto (fun i => r i / (3 / 4 - ‖z i‖)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => (3 / 4 : ℝ) * (r i / (3 / 4 - ‖z i‖)))
      atTop (𝓝 0) := by simpa using hrel.const_mul (3 / 4 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun i => (hr i).le)
  intro i
  have hD : 0 < 3 / 4 - ‖z i‖ := sub_pos.mpr (hz i)
  have hDle : 3 / 4 - ‖z i‖ ≤ 3 / 4 := by linarith [norm_nonneg (z i)]
  have hfrac : 0 < r i / (3 / 4 - ‖z i‖) := div_pos (hr i) hD
  have heq : r i = (r i / (3 / 4 - ‖z i‖)) * (3 / 4 - ‖z i‖) :=
    (div_mul_cancel₀ _ hD.ne').symm
  rw [heq]
  nlinarith

/-- All balls of a fixed multiple of the bad scale eventually stay in the Lipschitz region. -/
lemma eventually_nearby_ball_subset {E : Type*} [NormedAddCommGroup E]
    {z : ℕ → E} {r : ℕ → ℝ}
    (hz : ∀ i, ‖z i‖ < 3 / 4) (hr : Tendsto r atTop (𝓝 0)) (M : ℝ) :
    ∀ᶠ i in atTop, ∀ w h : E, ‖w - z i‖ ≤ M * r i → ‖h‖ ≤ M * r i →
      w ∈ Metric.closedBall (0 : E) (7 / 8) ∧
        w + h ∈ Metric.closedBall (0 : E) (7 / 8) := by
  have hsmall : ∀ᶠ i in atTop, 2 * M * r i < 1 / 8 := by
    have hlim : Tendsto (fun i => 2 * M * r i) atTop (𝓝 0) := by
      simpa using hr.const_mul (2 * M)
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall] with i hi w h hw hh
  have hwNorm : ‖w‖ ≤ ‖w - z i‖ + ‖z i‖ := by
    simpa only [sub_add_cancel] using norm_add_le (w - z i) (z i)
  have hMr : 0 ≤ M * r i := (norm_nonneg _).trans hw
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hz i]
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hwh := norm_add_le w h
    linarith [hz i]

end Submission.Lib.IHarmRescaling
