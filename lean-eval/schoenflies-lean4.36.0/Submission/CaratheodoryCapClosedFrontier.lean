import Submission.CaratheodoryCapFrontier
import Submission.CaratheodoryArcBoundary
import Submission.CaratheodoryArcCollision

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcExtension_interior_mem_inverseCap_frontier
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (angle : normalizedArcAngleSet radius) :
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (closureInclusion (normalizedArcAngleSet radius) angle) : ℂ) ∈
      frontier (data.normalizedInverseCap center radius) := by
  have relative_frontier_mem :
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
          (closureInclusion (normalizedArcAngleSet radius) angle) : ℂ) ∈
        frontier (data.normalizedInverseCap center radius) ∩ complexJordanInside domains := by
    rw [data.normalizedInverseCap_relative_frontier_eq_normalizedInverseArcMap_range
      center_norm radius_pos radius_lt_two]
    refine ⟨angle, ?_⟩
    simpa using (data.coe_normalizedInverseArcExtension_interior center_norm radius_pos
      radius_lt_two energy_lt_top angle).symm
  exact relative_frontier_mem.1

theorem normalizedInverseArcLeftEndpoint_mem_inverseCap_frontier
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      frontier (data.normalizedInverseCap center radius) := by
  let angleSequence : ℕ → closure (normalizedArcAngleSet radius) := fun n ↦
    closureInclusion (normalizedArcAngleSet radius)
      (normalizedArcLeftApproach radius radius_lt_two n)
  let valueSequence : ℕ → ℂ := fun n ↦
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (angleSequence n) : ℂ)
  have angle_tendsto : Tendsto angleSequence atTop
      (𝓝 (normalizedArcLeftEndpointAngle radius radius_lt_two)) :=
    closureInclusion_normalizedArcLeftApproach_tendsto radius radius_lt_two
  have extension_tendsto : Tendsto
      (fun n ↦ data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (angleSequence n)) atTop
      (𝓝 (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two)) :=
    (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
      energy_lt_top).continuousAt.tendsto.comp angle_tendsto
  have value_tendsto : Tendsto valueSequence atTop
      (𝓝 (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos
        radius_lt_two : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp extension_tendsto
  exact isClosed_frontier.mem_of_tendsto value_tendsto
    (Filter.Eventually.of_forall fun n ↦ by
      simpa [valueSequence, angleSequence] using
        data.normalizedInverseArcExtension_interior_mem_inverseCap_frontier center_norm
          radius_pos radius_lt_two energy_lt_top
          (normalizedArcLeftApproach radius radius_lt_two n))

theorem normalizedInverseArcRightEndpoint_mem_inverseCap_frontier
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two : ℂ) ∈
      frontier (data.normalizedInverseCap center radius) := by
  let angleSequence : ℕ → closure (normalizedArcAngleSet radius) := fun n ↦
    closureInclusion (normalizedArcAngleSet radius)
      (normalizedArcRightApproach radius radius_lt_two n)
  let valueSequence : ℕ → ℂ := fun n ↦
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (angleSequence n) : ℂ)
  have angle_tendsto : Tendsto angleSequence atTop
      (𝓝 (normalizedArcRightEndpointAngle radius radius_lt_two)) :=
    closureInclusion_normalizedArcRightApproach_tendsto radius radius_lt_two
  have extension_tendsto : Tendsto
      (fun n ↦ data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (angleSequence n)) atTop
      (𝓝 (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)) :=
    (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
      energy_lt_top).continuousAt.tendsto.comp angle_tendsto
  have value_tendsto : Tendsto valueSequence atTop
      (𝓝 (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos
        radius_lt_two : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp extension_tendsto
  exact isClosed_frontier.mem_of_tendsto value_tendsto
    (Filter.Eventually.of_forall fun n ↦ by
      simpa [valueSequence, angleSequence] using
        data.normalizedInverseArcExtension_interior_mem_inverseCap_frontier center_norm
          radius_pos radius_lt_two energy_lt_top
          (normalizedArcRightApproach radius radius_lt_two n))

theorem normalizedInverseArcExtension_range_subset_inverseCap_frontier
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (fun angle : closure (normalizedArcAngleSet radius) ↦
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        angle : ℂ)) ⊆ frontier (data.normalizedInverseCap center radius) := by
  rintro _ ⟨angle, rfl⟩
  rcases normalizedArcClosure_point_cases radius_lt_two angle with
    angle_left | ⟨interior_angle, angle_interior⟩ | angle_right
  · rw [angle_left]
    exact data.normalizedInverseArcLeftEndpoint_mem_inverseCap_frontier center_norm radius_pos
      radius_lt_two energy_lt_top
  · rw [angle_interior]
    exact data.normalizedInverseArcExtension_interior_mem_inverseCap_frontier center_norm
      radius_pos radius_lt_two energy_lt_top interior_angle
  · rw [angle_right]
    exact data.normalizedInverseArcRightEndpoint_mem_inverseCap_frontier center_norm radius_pos
      radius_lt_two energy_lt_top

end JordanInsideRiemannData

end Submission
