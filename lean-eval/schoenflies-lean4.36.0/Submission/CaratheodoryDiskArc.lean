import Submission.CaratheodoryArcLength

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def diskCircleHalfAngle (radius : ℝ) : ℝ :=
  Real.arccos (radius / 2)

noncomputable def diskCircleArc (center : ℂ) (radius angle : ℝ) : ℂ :=
  center * (1 - circleMap 0 radius angle)

theorem diskCircleArc_mem_center_sphere {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_nonneg : 0 ≤ radius) (angle : ℝ) :
    diskCircleArc center radius angle ∈ Metric.sphere center radius := by
  rw [mem_sphere, Complex.dist_eq]
  have difference : diskCircleArc center radius angle - center =
      -(center * circleMap 0 radius angle) := by
    simp [diskCircleArc]
    ring
  rw [difference, norm_neg, norm_mul, center_norm, one_mul, norm_circleMap_zero,
    abs_of_nonneg radius_nonneg]

theorem norm_sq_diskCircleArc {center : ℂ} (center_norm : ‖center‖ = 1)
    (radius angle : ℝ) :
    ‖diskCircleArc center radius angle‖ ^ 2 =
      1 + radius ^ 2 - 2 * radius * Real.cos angle := by
  rw [diskCircleArc, norm_mul, center_norm, one_mul, Complex.sq_norm]
  simp [circleMap, Complex.normSq_apply, Complex.exp_mul_I,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq angle]

theorem diskCircleArc_endpoint_mem_sphere {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_nonneg : 0 ≤ radius) (radius_le_two : radius ≤ 2) :
    diskCircleArc center radius (diskCircleHalfAngle radius) ∈
      Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_diskCircleArc center_norm]
  rw [diskCircleHalfAngle, Real.cos_arccos] <;> nlinarith

theorem diskCircleArc_neg_endpoint_mem_sphere {center : ℂ}
    (center_norm : ‖center‖ = 1) {radius : ℝ} (radius_nonneg : 0 ≤ radius)
    (radius_le_two : radius ≤ 2) :
    diskCircleArc center radius (-diskCircleHalfAngle radius) ∈
      Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_diskCircleArc center_norm, Real.cos_neg]
  rw [diskCircleHalfAngle, Real.cos_arccos] <;> nlinarith

theorem diskCircleArc_mem_ball_of_mem_Ioo {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {angle : ℝ} (angle_mem : angle ∈
      Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) :
    diskCircleArc center radius angle ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right]
  rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one]
  rw [norm_sq_diskCircleArc center_norm]
  have half_pos : 0 < diskCircleHalfAngle radius := by
    rw [diskCircleHalfAngle, Real.arccos_pos]
    linarith
  have abs_angle_lt : |angle| < diskCircleHalfAngle radius := by
    rw [abs_lt]
    exact angle_mem
  have abs_nonneg : 0 ≤ |angle| := abs_nonneg _
  have half_le_pi : diskCircleHalfAngle radius ≤ Real.pi :=
    Real.arccos_le_pi _
  have cos_half_lt_cos_abs :
      Real.cos (diskCircleHalfAngle radius) < Real.cos |angle| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi abs_nonneg half_le_pi abs_angle_lt
  rw [Real.cos_abs] at cos_half_lt_cos_abs
  rw [diskCircleHalfAngle, Real.cos_arccos] at cos_half_lt_cos_abs <;> nlinarith

theorem diskCircleArc_injOn {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) :
    Set.InjOn (diskCircleArc center radius)
      (Set.Icc (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) := by
  have center_ne : center ≠ 0 := by
    intro center_eq
    simp [center_eq] at center_norm
  have half_lt_pi : diskCircleHalfAngle radius < Real.pi := by
    rw [diskCircleHalfAngle, Real.arccos_lt_pi]
    linarith
  intro left left_mem right right_mem arcs_eq
  have angle_distance : |left - right| < 2 * Real.pi := by
    rw [abs_lt]
    constructor <;> linarith [left_mem.1, left_mem.2, right_mem.1, right_mem.2]
  have multiplied_eq :
      center * circleMap 0 radius left = center * circleMap 0 radius right := by
    dsimp [diskCircleArc] at arcs_eq
    apply sub_left_injective (b := center)
    simpa [mul_sub] using arcs_eq
  have circle_eq : circleMap 0 radius left = circleMap 0 radius right :=
    mul_left_cancel₀ center_ne multiplied_eq
  exact eq_of_circleMap_eq radius_pos.ne' angle_distance circle_eq

end Submission
