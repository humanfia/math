import Submission.CaratheodoryDiskArc

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

theorem hasDerivAt_diskCircleArc (center : ℂ) (radius angle : ℝ) :
    HasDerivAt (diskCircleArc center radius)
      (-center * (circleMap 0 radius angle * Complex.I)) angle := by
  have difference := (hasDerivAt_const angle (1 : ℂ)).sub
    (hasDerivAt_circleMap 0 radius angle)
  let leftMul : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) center
  have product := leftMul.hasFDerivAt.comp_hasDerivAt angle difference
  have product' : HasDerivAt (leftMul ∘ fun x : ℝ => 1 - circleMap 0 radius x)
      (-center * (circleMap 0 radius angle * Complex.I)) angle :=
    product.congr_deriv (by simp [leftMul])
  apply product'.congr_of_eventuallyEq
  exact Eventually.of_forall fun x ↦ by simp [leftMul, diskCircleArc]

theorem norm_deriv_diskCircleArc {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_nonneg : 0 ≤ radius) (angle : ℝ) :
    ‖deriv (diskCircleArc center radius) angle‖ = radius := by
  rw [(hasDerivAt_diskCircleArc center radius angle).deriv, norm_mul, norm_neg,
    center_norm, one_mul, norm_mul, norm_circleMap_zero, abs_of_nonneg radius_nonneg,
    Complex.norm_I, mul_one]

namespace JordanInsideRiemannData

theorem hasDerivAt_complexInverseMap_comp_diskCircleArc
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {angle : ℝ} (angle_mem : angle ∈
      Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) :
    HasDerivAt (data.complexInverseMap ∘ diskCircleArc center radius)
      (deriv data.complexInverseMap (diskCircleArc center radius angle) *
        (-center * (circleMap 0 radius angle * Complex.I))) angle := by
  have arc_mem : diskCircleArc center radius angle ∈ Metric.ball (0 : ℂ) 1 :=
    diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two angle_mem
  have outer_deriv : HasDerivAt data.complexInverseMap
      (deriv data.complexInverseMap (diskCircleArc center radius angle))
      (diskCircleArc center radius angle) :=
    (data.complexInverseMap_differentiable _ arc_mem).differentiableAt
      (isOpen_ball.mem_nhds arc_mem) |>.hasDerivAt
  have composed := outer_deriv.complexToReal_fderiv.comp_hasDerivAt angle
    (hasDerivAt_diskCircleArc center radius angle)
  simpa [smul_eq_mul] using composed

theorem norm_sq_deriv_complexInverseMap_comp_diskCircleArc
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {angle : ℝ} (angle_mem : angle ∈
      Set.Ioo (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius)) :
    ‖deriv (data.complexInverseMap ∘ diskCircleArc center radius) angle‖ ^ 2 =
      radius ^ 2 *
        ‖deriv data.complexInverseMap (diskCircleArc center radius angle)‖ ^ 2 := by
  rw [(data.hasDerivAt_complexInverseMap_comp_diskCircleArc center_norm radius_pos
    radius_lt_two angle_mem).deriv]
  rw [norm_mul, norm_mul, norm_neg, center_norm, one_mul, norm_mul,
    norm_circleMap_zero, abs_of_pos radius_pos, Complex.norm_I, mul_one]
  ring

theorem complexInverseMap_comp_diskCircleArc_contDiffOn_Icc
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {left right : ℝ} (left_mem : -diskCircleHalfAngle radius < left)
    (right_mem : right < diskCircleHalfAngle radius) :
    ContDiffOn ℝ 1 (data.complexInverseMap ∘ diskCircleArc center radius)
      (Set.Icc left right) := by
  have arc_contDiff : ContDiff ℝ 1 (diskCircleArc center radius) := by
    change ContDiff ℝ 1 (fun angle : ℝ => center * (1 - circleMap 0 radius angle))
    let leftMul : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) center
    have difference : ContDiff ℝ 1 (fun angle : ℝ => 1 - circleMap 0 radius angle) :=
      contDiff_const.sub (contDiff_circleMap 0 radius)
    change ContDiff ℝ 1 (leftMul ∘ fun angle : ℝ => 1 - circleMap 0 radius angle)
    exact leftMul.contDiff.comp difference
  apply data.complexInverseMap_real_contDiffOn.comp arc_contDiff.contDiffOn
  intro angle angle_mem
  apply diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two
  exact ⟨left_mem.trans_le angle_mem.1, angle_mem.2.trans_lt right_mem⟩

end JordanInsideRiemannData

end Submission
