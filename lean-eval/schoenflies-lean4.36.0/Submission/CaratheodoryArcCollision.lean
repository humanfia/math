import Submission.CaratheodoryArcBoundary

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem complexInverseMap_injOn_unitBall
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
    Set.InjOn data.complexInverseMap (Metric.ball (0 : ℂ) 1) := by
  intro left left_mem right right_mem inverse_eq
  have mapped_eq := congrArg data.complexMap inverse_eq
  rw [data.complexMap_inverse left left_mem, data.complexMap_inverse right right_mem] at mapped_eq
  exact mapped_eq

theorem normalizedInverseArcMap_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    Function.Injective
      (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two) := by
  intro left right image_eq
  apply Subtype.ext
  apply diskCircleArc_injOn center_norm radius_pos
  · exact ⟨left.property.1.le, left.property.2.le⟩
  · exact ⟨right.property.1.le, right.property.2.le⟩
  apply data.complexInverseMap_injOn_unitBall
  · exact diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two left.property
  · exact diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two right.property
  exact congrArg Subtype.val image_eq

end JordanInsideRiemannData

end Submission

namespace Submission

theorem normalizedArcClosure_point_cases {radius : ℝ} (radius_lt_two : radius < 2)
    (point : closure (normalizedArcAngleSet radius)) :
    point = normalizedArcLeftEndpointAngle radius radius_lt_two ∨
      (∃ angle : normalizedArcAngleSet radius,
        point = closureInclusion (normalizedArcAngleSet radius) angle) ∨
      point = normalizedArcRightEndpointAngle radius radius_lt_two := by
  have point_mem : (point : ℝ) ∈
      Set.Icc (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) := by
    rw [← closure_normalizedArcAngleSet radius_lt_two]
    exact point.property
  rcases lt_or_eq_of_le point_mem.1 with point_lower | point_left
  · rcases lt_or_eq_of_le point_mem.2 with point_upper | point_right
    · right
      left
      let angle : normalizedArcAngleSet radius := ⟨point, point_lower, point_upper⟩
      exact ⟨angle, Subtype.ext rfl⟩
    · right
      right
      apply Subtype.ext
      exact point_right
  · left
    apply Subtype.ext
    exact point_left.symm

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcExtension_interior_injective
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Function.Injective (fun angle : normalizedArcAngleSet radius ↦
      data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (closureInclusion (normalizedArcAngleSet radius) angle)) := by
  intro left right extension_eq
  dsimp only at extension_eq
  rw [data.normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
      energy_lt_top left,
    data.normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
      energy_lt_top right] at extension_eq
  apply data.normalizedInverseArcMap_injective center_norm radius_pos radius_lt_two
  apply Subtype.ext
  exact congrArg (fun point : closure (complexJordanInside domains) ↦ (point : ℂ)) extension_eq

theorem normalizedInverseArcLeftEndpoint_ne_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (angle : normalizedArcAngleSet radius) :
    data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
      data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (closureInclusion (normalizedArcAngleSet radius) angle) := by
  intro endpoint_eq
  have coe_eq := congrArg Subtype.val endpoint_eq
  rw [data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
    energy_lt_top angle] at coe_eq
  apply data.normalizedInverseArcLeftEndpoint_not_mem_complexInside center_norm radius_pos
    radius_lt_two energy_lt_top
  rw [coe_eq]
  exact (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle).property

theorem normalizedInverseArcRightEndpoint_ne_interior
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (angle : normalizedArcAngleSet radius) :
    data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two ≠
      data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (closureInclusion (normalizedArcAngleSet radius) angle) := by
  intro endpoint_eq
  have coe_eq := congrArg Subtype.val endpoint_eq
  rw [data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
    energy_lt_top angle] at coe_eq
  apply data.normalizedInverseArcRightEndpoint_not_mem_complexInside center_norm radius_pos
    radius_lt_two energy_lt_top
  rw [coe_eq]
  exact (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle).property

end JordanInsideRiemannData

end Submission

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcExtension_eq_cases
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    {left right : closure (normalizedArcAngleSet radius)}
    (extension_eq :
      data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two left =
        data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two right) :
    left = right ∨
      (left = normalizedArcLeftEndpointAngle radius radius_lt_two ∧
        right = normalizedArcRightEndpointAngle radius radius_lt_two) ∨
      (left = normalizedArcRightEndpointAngle radius radius_lt_two ∧
        right = normalizedArcLeftEndpointAngle radius radius_lt_two) := by
  rcases normalizedArcClosure_point_cases radius_lt_two left with left_eq | left_interior | left_eq
  · rcases normalizedArcClosure_point_cases radius_lt_two right with right_eq | right_interior | right_eq
    · left
      exact left_eq.trans right_eq.symm
    · obtain ⟨angle, right_eq⟩ := right_interior
      exfalso
      apply data.normalizedInverseArcLeftEndpoint_ne_interior center_norm radius_pos radius_lt_two
        energy_lt_top angle
      simpa [left_eq, right_eq, normalizedInverseArcLeftEndpoint] using extension_eq
    · right
      left
      exact ⟨left_eq, right_eq⟩
  · obtain ⟨leftAngle, left_eq⟩ := left_interior
    rcases normalizedArcClosure_point_cases radius_lt_two right with right_eq | right_interior | right_eq
    · exfalso
      apply data.normalizedInverseArcLeftEndpoint_ne_interior center_norm radius_pos radius_lt_two
        energy_lt_top leftAngle
      simpa [left_eq, right_eq, normalizedInverseArcLeftEndpoint] using extension_eq.symm
    · obtain ⟨rightAngle, right_eq⟩ := right_interior
      left
      have angles_eq := data.normalizedInverseArcExtension_interior_injective center_norm radius_pos
        radius_lt_two energy_lt_top
      have : leftAngle = rightAngle := by
        apply angles_eq
        simpa [left_eq, right_eq] using extension_eq
      rw [left_eq, right_eq, this]
    · exfalso
      apply data.normalizedInverseArcRightEndpoint_ne_interior center_norm radius_pos radius_lt_two
        energy_lt_top leftAngle
      simpa [left_eq, right_eq, normalizedInverseArcRightEndpoint] using extension_eq.symm
  · rcases normalizedArcClosure_point_cases radius_lt_two right with right_eq | right_interior | right_eq
    · right
      right
      exact ⟨left_eq, right_eq⟩
    · obtain ⟨angle, right_eq⟩ := right_interior
      exfalso
      apply data.normalizedInverseArcRightEndpoint_ne_interior center_norm radius_pos radius_lt_two
        energy_lt_top angle
      simpa [left_eq, right_eq, normalizedInverseArcRightEndpoint] using extension_eq
    · left
      exact left_eq.trans right_eq.symm

end JordanInsideRiemannData

end Submission

namespace Submission

theorem normalizedArcLeftEndpointAngle_ne_right {radius : ℝ} (radius_lt_two : radius < 2) :
    normalizedArcLeftEndpointAngle radius radius_lt_two ≠
      normalizedArcRightEndpointAngle radius radius_lt_two := by
  intro endpoints_eq
  have values_eq := congrArg Subtype.val endpoints_eq
  change -diskCircleHalfAngle radius = diskCircleHalfAngle radius at values_eq
  linarith [diskCircleHalfAngle_pos radius_lt_two]

namespace JordanInsideRiemannData

theorem normalizedInverseArcExtension_injective_iff_endpoints_ne
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Function.Injective
        (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two) ↔
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two := by
  constructor
  · intro extension_injective endpoints_eq
    apply normalizedArcLeftEndpointAngle_ne_right radius_lt_two
    apply extension_injective
    simpa [normalizedInverseArcLeftEndpoint, normalizedInverseArcRightEndpoint] using endpoints_eq
  · intro endpoints_ne left right extension_eq
    rcases data.normalizedInverseArcExtension_eq_cases center_norm radius_pos radius_lt_two
      energy_lt_top extension_eq with points_eq | endpoints | endpoints
    · exact points_eq
    · exfalso
      apply endpoints_ne
      simpa [endpoints.1, endpoints.2, normalizedInverseArcLeftEndpoint,
        normalizedInverseArcRightEndpoint] using extension_eq
    · exfalso
      apply endpoints_ne
      simpa [endpoints.1, endpoints.2, normalizedInverseArcLeftEndpoint,
        normalizedInverseArcRightEndpoint] using extension_eq.symm

theorem normalizedInverseArcExtension_isClosedEmbedding_of_endpoints_ne
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_ne :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two ≠
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Topology.IsClosedEmbedding
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two) := by
  letI : CompactSpace (closure (normalizedArcAngleSet radius)) :=
    isCompact_iff_compactSpace.mp (by
      rw [closure_normalizedArcAngleSet radius_lt_two]
      exact isCompact_Icc)
  apply (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
    energy_lt_top).isClosedEmbedding
  exact (data.normalizedInverseArcExtension_injective_iff_endpoints_ne center_norm radius_pos
    radius_lt_two energy_lt_top).mpr endpoints_ne

end JordanInsideRiemannData

end Submission
