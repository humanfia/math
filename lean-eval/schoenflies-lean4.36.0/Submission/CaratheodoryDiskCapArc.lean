import Submission.CaratheodoryDiskCap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

theorem exists_diskCircleArc_eq_of_mem_centerSphere_inter_unitBall
    {center point : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (point_mem : point ∈ Metric.sphere center radius ∩ Metric.ball (0 : ℂ) 1) :
    ∃ angle ∈ Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius),
      diskCircleArc center radius angle = point := by
  have center_ne : center ≠ 0 := by
    intro center_eq
    simp [center_eq] at center_norm
  have radius_ne : (radius : ℂ) ≠ 0 := by
    exact_mod_cast radius_pos.ne'
  have denominator_ne : center * (radius : ℂ) ≠ 0 :=
    mul_ne_zero center_ne radius_ne
  have numerator_norm : ‖center - point‖ = radius := by
    have sphere_distance : dist point center = radius := point_mem.1
    rw [Complex.dist_eq] at sphere_distance
    calc
      ‖center - point‖ = ‖point - center‖ := by rw [← norm_neg, neg_sub]
      _ = radius := sphere_distance
  let direction : ℂ := (center - point) / (center * (radius : ℂ))
  have direction_norm : ‖direction‖ = 1 := by
    dsimp [direction]
    rw [norm_div, numerator_norm, norm_mul, center_norm, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos radius_pos, div_self radius_pos.ne']
  let directionCircle : Circle :=
    ⟨direction, mem_sphere_zero_iff_norm.mpr direction_norm⟩
  let angle : ℝ := Complex.arg directionCircle
  have exp_angle_eq_direction : Complex.exp (angle * Complex.I) = direction := by
    exact congrArg Subtype.val (Circle.exp_arg directionCircle)
  have denominator_mul_direction :
      (center * (radius : ℂ)) * direction = center - point := by
    dsimp [direction]
    exact mul_div_cancel₀ _ denominator_ne
  have arc_eq : diskCircleArc center radius angle = point := by
    rw [diskCircleArc, circleMap, zero_add, exp_angle_eq_direction]
    calc
      center * (1 - (radius : ℂ) * direction) =
          center - (center * (radius : ℂ)) * direction := by ring
      _ = center - (center - point) := by rw [denominator_mul_direction]
      _ = point := by ring
  have angle_abs_le_pi : |angle| ≤ Real.pi := by
    rw [abs_le]
    exact ⟨(Complex.neg_pi_lt_arg directionCircle).le,
      Complex.arg_le_pi directionCircle⟩
  have point_norm_lt : ‖point‖ < 1 := by
    simpa [mem_ball, dist_zero_right] using point_mem.2
  have angle_cos_gt : radius / 2 < Real.cos angle := by
    have arc_norm_sq := norm_sq_diskCircleArc center_norm radius angle
    rw [arc_eq] at arc_norm_sq
    have point_norm_sq_lt : ‖point‖ ^ 2 < 1 := by nlinarith [norm_nonneg point]
    nlinarith
  have radius_half_mem : radius / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith
  have angle_abs_lt : |angle| < diskCircleHalfAngle radius := by
    by_contra angle_not_lt
    have half_le_abs : diskCircleHalfAngle radius ≤ |angle| := le_of_not_gt angle_not_lt
    have cos_abs_le_half : Real.cos |angle| ≤ Real.cos (diskCircleHalfAngle radius) :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        (Real.arccos_nonneg _) angle_abs_le_pi half_le_abs
    rw [Real.cos_abs, diskCircleHalfAngle,
      Real.cos_arccos radius_half_mem.1 radius_half_mem.2] at cos_abs_le_half
    linarith
  refine ⟨angle, ?_, arc_eq⟩
  rw [abs_lt] at angle_abs_lt
  exact angle_abs_lt

theorem diskCircleArc_image_normalizedAngleSet
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    diskCircleArc center radius ''
        Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) =
      Metric.sphere center radius ∩ Metric.ball (0 : ℂ) 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨angle, angle_mem, rfl⟩
    exact ⟨diskCircleArc_mem_center_sphere center_norm radius_pos.le angle,
      diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two angle_mem⟩
  · intro point point_mem
    obtain ⟨angle, angle_mem, arc_eq⟩ :=
      exists_diskCircleArc_eq_of_mem_centerSphere_inter_unitBall center_norm radius_pos
        radius_lt_two point_mem
    exact ⟨angle, angle_mem, arc_eq⟩

theorem diskCircleArc_image_eq_normalizedDiskCap_frontier_inter_unitBall
    {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    diskCircleArc center radius ''
        Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) =
      frontier (normalizedDiskCap center radius) ∩ Metric.ball (0 : ℂ) 1 := by
  rw [diskCircleArc_image_normalizedAngleSet center_norm radius_pos radius_lt_two,
    normalizedDiskCap_frontier_inter_unitBall radius_pos]

end Submission
