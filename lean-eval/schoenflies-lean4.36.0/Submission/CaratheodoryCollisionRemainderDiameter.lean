import Submission.CaratheodorySelectedRadiusRoutes
import Submission.CaratheodoryRemainderTransport

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def normalizedRemainderHalfPoint (center : ℂ) : ℂ :=
  (-1 / 2 : ℝ) • center

theorem norm_normalizedRemainderHalfPoint {center : ℂ} (center_norm : ‖center‖ = 1) :
    ‖normalizedRemainderHalfPoint center‖ = 1 / 2 := by
  simp [normalizedRemainderHalfPoint, center_norm]

theorem normalizedRemainderHalfPoint_dist_center {center : ℂ} (center_norm : ‖center‖ = 1) :
    dist (normalizedRemainderHalfPoint center) center = 3 / 2 := by
  rw [Complex.dist_eq]
  change ‖(-1 / 2 : ℝ) • center - center‖ = 3 / 2
  have difference : (-1 / 2 : ℝ) • center - center = (-3 / 2 : ℝ) • center := by
    module
  rw [difference, norm_smul, center_norm]
  norm_num [Real.norm_eq_abs]

theorem normalizedRemainderHalfPoint_mem_unitBall {center : ℂ}
    (center_norm : ‖center‖ = 1) :
    normalizedRemainderHalfPoint center ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_normalizedRemainderHalfPoint center_norm]
  norm_num

theorem normalizedRemainderHalfPoint_mem_normalizedDiskRemainder
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ} (radius_lt_one : radius < 1) :
    normalizedRemainderHalfPoint center ∈ normalizedDiskRemainder center radius := by
  refine ⟨normalizedRemainderHalfPoint_mem_unitBall center_norm, ?_⟩
  rw [Metric.mem_closedBall, normalizedRemainderHalfPoint_dist_center center_norm]
  exact not_le.mpr (radius_lt_one.trans (by norm_num))

namespace JordanInsideRiemannData

noncomputable def normalizedInversePlaneRemainderZeroWitness
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) : Plane :=
  planeComplexHomeomorph.symm (data.complexInverseMap 0)

noncomputable def normalizedInversePlaneRemainderHalfWitness
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) : Plane :=
  planeComplexHomeomorph.symm
    (data.complexInverseMap (normalizedRemainderHalfPoint center))

noncomputable def normalizedInversePlaneRemainderSeparation
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) : ℝ :=
  dist data.normalizedInversePlaneRemainderZeroWitness
    (data.normalizedInversePlaneRemainderHalfWitness center)

theorem normalizedInversePlaneRemainderZeroWitness_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    data.normalizedInversePlaneRemainderZeroWitness ∈
      data.normalizedInversePlaneRemainder center radius := by
  rw [normalizedInversePlaneRemainderZeroWitness, normalizedInversePlaneRemainder,
    normalizedInverseRemainder]
  refine ⟨data.complexInverseMap 0, ⟨0, ?_, rfl⟩, rfl⟩
  refine ⟨mem_ball_self (by norm_num), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_left, center_norm]
  exact not_le.mpr radius_lt_one

theorem normalizedInversePlaneRemainderHalfWitness_mem
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    data.normalizedInversePlaneRemainderHalfWitness center ∈
      data.normalizedInversePlaneRemainder center radius := by
  rw [normalizedInversePlaneRemainderHalfWitness, normalizedInversePlaneRemainder,
    normalizedInverseRemainder]
  exact ⟨data.complexInverseMap (normalizedRemainderHalfPoint center),
    ⟨normalizedRemainderHalfPoint center,
      normalizedRemainderHalfPoint_mem_normalizedDiskRemainder center_norm radius_lt_one, rfl⟩,
    rfl⟩

theorem normalizedInversePlaneRemainderZeroWitness_ne_halfWitness
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    data.normalizedInversePlaneRemainderZeroWitness ≠
      data.normalizedInversePlaneRemainderHalfWitness center := by
  have halfPoint_ne_zero : normalizedRemainderHalfPoint center ≠ 0 := by
    intro point_eq
    have norm_eq := congrArg norm point_eq
    rw [norm_normalizedRemainderHalfPoint center_norm, norm_zero] at norm_eq
    norm_num at norm_eq
  have inverse_ne : data.complexInverseMap 0 ≠
      data.complexInverseMap (normalizedRemainderHalfPoint center) := by
    intro inverse_eq
    have map_eq := congrArg data.complexMap inverse_eq
    rw [data.complexMap_inverse 0 (mem_ball_self (by norm_num)),
      data.complexMap_inverse _ (normalizedRemainderHalfPoint_mem_unitBall center_norm)] at map_eq
    exact halfPoint_ne_zero map_eq.symm
  intro witness_eq
  exact inverse_ne (planeComplexHomeomorph.symm.injective witness_eq)

theorem normalizedInversePlaneRemainderSeparation_pos
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    0 < data.normalizedInversePlaneRemainderSeparation center := by
  rw [normalizedInversePlaneRemainderSeparation]
  exact dist_pos.mpr
    (data.normalizedInversePlaneRemainderZeroWitness_ne_halfWitness center_norm)

theorem normalizedInversePlaneRemainderSeparation_le_diam
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    data.normalizedInversePlaneRemainderSeparation center ≤
      Metric.diam (data.normalizedInversePlaneRemainder center radius) := by
  rw [normalizedInversePlaneRemainderSeparation]
  exact Metric.dist_le_diam_of_mem
    (domains.inside_isBounded.subset
      (data.normalizedInversePlaneRemainder_subset_originalInside center radius))
    (data.normalizedInversePlaneRemainderZeroWitness_mem center_norm radius_lt_one)
    (data.normalizedInversePlaneRemainderHalfWitness_mem center_norm radius_lt_one)

end JordanInsideRiemannData

end Submission
