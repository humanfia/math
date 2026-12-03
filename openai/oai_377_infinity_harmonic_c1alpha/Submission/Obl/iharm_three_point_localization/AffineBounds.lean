import Submission.Obl.iharm_three_point_localization.Basic

open Metric Set

noncomputable section

namespace Submission.Obl.iharm_three_point_localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma affine_slope_bound {u : E → ℝ} {P : E} {a L ε : ℝ}
    (hε : ε ≤ 1)
    (hlip : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      |u x - u y| ≤ L * ‖x - y‖)
    (hflat : ∀ x ∈ ball (0 : E) 1, |u x - inner ℝ P x - a| ≤ ε) :
    ‖P‖ ≤ |L| + 4 := by
  by_cases hP : P = 0
  · simp only [hP, norm_zero]
    positivity
  have hnorm : 0 < ‖P‖ := norm_pos_iff.mpr hP
  let x : E := (1 / (2 * ‖P‖)) • P
  have hxnorm : ‖x‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * ‖P‖))]
    field_simp
  have hinner : inner ℝ P x = ‖P‖ / 2 := by
    simp only [x, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    <;> ring
  have hx : x ∈ ball (0 : E) 1 := by simpa [mem_ball, dist_zero_right, hxnorm] using (by norm_num : (1 / 2 : ℝ) < 1)
  have h0 : (0 : E) ∈ ball (0 : E) 1 := by simp
  have hfx := abs_le.mp (hflat x hx)
  have hf0 := abs_le.mp (hflat 0 h0)
  have hL := (abs_le.mp (hlip x hx 0 h0)).2
  simp only [inner_zero_right, sub_zero] at hf0 hL
  rw [hxnorm] at hL
  rw [hinner] at hfx
  have hLabs := le_abs_self L
  linarith

lemma affine_residual_lipschitz {u : E → ℝ} {P : E} {a L Q : ℝ}
    (hP : ‖P‖ ≤ Q)
    (hlip : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      |u x - u y| ≤ L * ‖x - y‖) :
    ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1,
      |(u x - inner ℝ P x - a) - (u y - inner ℝ P y - a)| ≤
        (|L| + Q) * ‖x - y‖ := by
  intro x hx y hy
  calc
    |(u x - inner ℝ P x - a) - (u y - inner ℝ P y - a)| =
        |(u x - u y) - inner ℝ P (x - y)| := by rw [inner_sub_right]; congr 1; ring
    _ ≤ |u x - u y| + |inner ℝ P (x - y)| := abs_sub _ _
    _ ≤ L * ‖x - y‖ + ‖P‖ * ‖x - y‖ :=
      add_le_add (hlip x hx y hy) (abs_real_inner_le_norm _ _)
    _ ≤ (|L| + Q) * ‖x - y‖ := by
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg (x - y))
      have h2 := mul_le_mul_of_nonneg_right hP (norm_nonneg (x - y))
      nlinarith

lemma affine_midpoint_defect (u : E → ℝ) (P : E) (a : ℝ) (x y : E) :
    (u x - inner ℝ P x - a) + (u y - inner ℝ P y - a) -
      2 * (u ((1 / 2 : ℝ) • (x + y)) - inner ℝ P ((1 / 2 : ℝ) • (x + y)) - a) =
    u x + u y - 2 * u ((1 / 2 : ℝ) • (x + y)) := by
  simp only [inner_smul_right, inner_add_right]
  ring

end Submission.Obl.iharm_three_point_localization
