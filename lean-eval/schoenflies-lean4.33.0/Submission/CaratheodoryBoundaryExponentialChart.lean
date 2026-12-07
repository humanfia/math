import Submission.CaratheodoryBoundaryArcCollapse

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable section

noncomputable def complexBoundaryExponentialChart (center point : ℂ) : ℂ :=
  center * Complex.exp (Complex.I * point)

@[simp]
theorem complexBoundaryExponentialChart_zero (center : ℂ) :
    complexBoundaryExponentialChart center 0 = center := by
  simp [complexBoundaryExponentialChart]

theorem complexBoundaryExponentialChart_norm
    {center : ℂ} (center_norm : ‖center‖ = 1) (point : ℂ) :
    ‖complexBoundaryExponentialChart center point‖ = Real.exp (-point.im) := by
  rw [complexBoundaryExponentialChart, norm_mul, center_norm, one_mul, Complex.norm_exp]
  congr 2
  simp

theorem complexBoundaryExponentialChart_differentiable (center : ℂ) :
    Differentiable ℂ (complexBoundaryExponentialChart center) := by
  exact (Complex.differentiable_exp.comp
    ((differentiable_const Complex.I).mul differentiable_id)).const_mul center

theorem complexBoundaryExponentialChart_continuous (center : ℂ) :
    Continuous (complexBoundaryExponentialChart center) :=
  (complexBoundaryExponentialChart_differentiable center).continuous

theorem complexBoundaryExponentialChart_mem_unitBall_iff
    {center : ℂ} (center_norm : ‖center‖ = 1) (point : ℂ) :
    complexBoundaryExponentialChart center point ∈ Metric.ball (0 : ℂ) 1 ↔
      0 < point.im := by
  rw [mem_ball, dist_zero_right, complexBoundaryExponentialChart_norm center_norm,
    Real.exp_lt_one_iff]
  constructor <;> intro hypothesis <;> linarith

theorem complexBoundaryExponentialChart_mem_closedUnitBall_iff
    {center : ℂ} (center_norm : ‖center‖ = 1) (point : ℂ) :
    complexBoundaryExponentialChart center point ∈ Metric.closedBall (0 : ℂ) 1 ↔
      0 ≤ point.im := by
  rw [mem_closedBall, dist_zero_right, complexBoundaryExponentialChart_norm center_norm,
    Real.exp_le_one_iff]
  constructor <;> intro hypothesis <;> linarith

theorem complexBoundaryExponentialChart_mem_unitSphere_iff
    {center : ℂ} (center_norm : ‖center‖ = 1) (point : ℂ) :
    complexBoundaryExponentialChart center point ∈ Metric.sphere (0 : ℂ) 1 ↔
      point.im = 0 := by
  rw [mem_sphere, dist_zero_right, complexBoundaryExponentialChart_norm center_norm,
    Real.exp_eq_one_iff]
  exact neg_eq_zero

theorem complexBoundaryExponentialChart_ofReal_mem_unitSphere
    {center : ℂ} (center_norm : ‖center‖ = 1) (parameter : ℝ) :
    complexBoundaryExponentialChart center parameter ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [complexBoundaryExponentialChart_mem_unitSphere_iff center_norm]
  exact Complex.ofReal_im parameter

theorem complexBoundaryExponentialChart_not_mem_closedUnitBall_iff
    {center : ℂ} (center_norm : ‖center‖ = 1) (point : ℂ) :
    complexBoundaryExponentialChart center point ∉ Metric.closedBall (0 : ℂ) 1 ↔
      point.im < 0 := by
  rw [complexBoundaryExponentialChart_mem_closedUnitBall_iff center_norm]
  exact not_le

theorem eventually_complexBoundaryExponentialChart_mem_ball
    (center : ℂ) {radius : ℝ} (radius_pos : 0 < radius) :
    ∀ᶠ point in 𝓝 (0 : ℂ),
      complexBoundaryExponentialChart center point ∈ Metric.ball center radius := by
  apply (complexBoundaryExponentialChart_continuous center).continuousAt.eventually
  have center_mem : center ∈ Metric.ball center radius := mem_ball_self radius_pos
  have neighborhood : Metric.ball center radius ∈ 𝓝 center :=
    isOpen_ball.mem_nhds center_mem
  rw [complexBoundaryExponentialChart_zero]
  change Metric.ball center radius ∈ 𝓝 center
  exact neighborhood

end

end Submission
