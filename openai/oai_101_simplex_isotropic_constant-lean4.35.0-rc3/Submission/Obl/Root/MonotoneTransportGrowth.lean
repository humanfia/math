import Mathlib

open Set Metric MeasureTheory InnerProductSpace

namespace Submission.Obl.Root

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity sends a ball in the direction of a support vector into a tail region. -/
lemma norm_le_three_norm_of_monotone_ball
    {x y z w u : E} (hu : ‖u‖ = 1) (hyu : inner ℝ y u = ‖y‖)
    (hz : z ∈ ball (x + u) (1 / 2 : ℝ))
    (hm : 0 ≤ inner ℝ (w - y) (z - x)) : ‖y‖ ≤ 3 * ‖w‖ := by
  have herr : ‖(z - x) - u‖ ≤ (1 / 2 : ℝ) := by
    have he : (z - x) - u = z - (x + u) := by abel
    have hz' : ‖z - (x + u)‖ < (1 / 2 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using hz
    simpa only [he] using hz'.le
  have hlow := (abs_real_inner_le_norm y ((z - x) - u)).trans
    (mul_le_mul_of_nonneg_left herr (norm_nonneg y))
  rw [inner_sub_right, hyu] at hlow
  have hnorm : ‖z - x‖ ≤ 3 / 2 := by
    have hn := norm_add_le ((z - x) - u) u
    rw [sub_add_cancel, hu] at hn
    linarith
  have hupp := (real_inner_le_norm w (z - x)).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg w))
  rw [inner_sub_left] at hm
  have hlo := (abs_le.mp hlow).1
  nlinarith

lemma norm_le_three_norm_of_monotone_ball_direction
    {x y z w : E} (hy : y ≠ 0)
    (hz : z ∈ ball (x + ‖y‖⁻¹ • y) (1 / 2 : ℝ))
    (hm : 0 ≤ inner ℝ (w - y) (z - x)) : ‖y‖ ≤ 3 * ‖w‖ := by
  apply norm_le_three_norm_of_monotone_ball (norm_smul_inv_norm (𝕜 := ℝ) hy) ?_ hz hm
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hy]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- A monotone support relation compares a source ball with a target tail, without
requiring any regularity of the transport map. -/
theorem source_ball_le_target_tail_of_monotone
    {π : Measure (E × E)} {μ ν : Measure E}
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    {R : Set (E × E)} (hR : ∀ᵐ p ∂π, p ∈ R)
    {x y : E} (hy : y ≠ 0)
    (hm : ∀ p ∈ R, 0 ≤ inner ℝ (p.2 - y) (p.1 - x)) :
    μ (ball (x + ‖y‖⁻¹ • y) (1 / 2 : ℝ)) ≤ ν {w | ‖y‖ / 3 ≤ ‖w‖} := by
  rw [← hfst, Measure.map_apply measurable_fst isOpen_ball.measurableSet,
    ← hsnd, Measure.map_apply measurable_snd
      (isClosed_le continuous_const continuous_norm).measurableSet]
  apply measure_mono_ae
  filter_upwards [hR] with p hp
  intro hball
  have h := norm_le_three_norm_of_monotone_ball_direction hy hball (hm p hp)
  change ‖y‖ / 3 ≤ ‖p.2‖
  linarith

end Submission.Obl.Root
