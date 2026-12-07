import Submission.CaratheodoryBoundaryCollisionSides

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInversePlaneValue_mem_remainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center point : ℂ} {radius : ℝ}
    (point_mem : point ∈ normalizedDiskRemainder center radius) :
    data.normalizedInversePlaneValue point ∈
      data.normalizedInversePlaneRemainder center radius := by
  rw [normalizedInversePlaneValue, normalizedInversePlaneRemainder,
    normalizedInverseRemainder]
  exact ⟨data.complexInverseMap point, ⟨point, point_mem, rfl⟩, rfl⟩

theorem normalizedInversePlaneBoundaryValue_mem_closure_remainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center target : ℂ}
    (target_norm : ‖target‖ = 1) {radius : ℝ}
    (target_mem : target ∉ Metric.closedBall center radius) :
    (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
      closure (data.normalizedInversePlaneRemainder center radius) := by
  let route := data.normalizedInversePlaneBoundaryCapRoute target target_norm
  have radial_mem_centerBall : ∀ᶠ n in atTop,
      route.radialSourcePoint n ∉ Metric.closedBall center radius :=
    (route.radialSourcePoint_tendsto_center target_norm).eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds target_mem)
  have radial_mem_unitBall : ∀ᶠ n in atTop,
      route.radialSourcePoint n ∈ Metric.ball (0 : ℂ) 1 :=
    Eventually.of_forall fun n ↦ (route.radialSourcePoint_mem_own_cap target_norm n).2
  have radial_image_mem : ∀ᶠ n in atTop,
      data.normalizedInversePlaneBoundaryRadialSequence target target_norm n ∈
        data.normalizedInversePlaneRemainder center radius := by
    filter_upwards [radial_mem_centerBall, radial_mem_unitBall] with n center_mem unit_mem
    apply data.normalizedInversePlaneValue_mem_remainder
    exact ⟨unit_mem, center_mem⟩
  apply isClosed_closure.mem_of_tendsto
    (data.normalizedInversePlaneBoundaryRadialSequence_tendsto_boundaryValue target target_norm)
  exact radial_image_mem.mono fun _ point_mem ↦ subset_closure point_mem

theorem normalizedInverseArcPlaneLoopMap_range_eq_path_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
      radius_lt_two endpoints_eq) =
      Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top) := by
  apply Set.Subset.antisymm
  · intro point point_mem
    have complex_mem : planeComplexHomeomorph point ∈
        ((↑) : closure (complexJordanInside domains) → ℂ) ''
          Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
            radius_lt_two) := by
      rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius
        radius_pos radius_lt_two endpoints_eq]
      exact ⟨point, point_mem, rfl⟩
    obtain ⟨extensionPoint, ⟨closureAngle, rfl⟩, extension_eq⟩ := complex_mem
    obtain ⟨parameter, parameter_eq⟩ :=
      normalizedArcClosurePath_surjective radius radius_lt_two closureAngle
    refine ⟨parameter, ?_⟩
    rw [data.normalizedInverseArcPlanePath_apply, parameter_eq]
    apply planeComplexHomeomorph.injective
    rw [planeComplexHomeomorph.apply_symm_apply]
    exact extension_eq
  · intro point point_mem
    obtain ⟨parameter, rfl⟩ := point_mem
    let closureAngle := normalizedArcClosurePath radius radius_lt_two parameter
    have complex_mem :
        (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
          closureAngle : ℂ) ∈
          planeComplexHomeomorph '' Set.range
            (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
              radius_lt_two endpoints_eq) := by
      rw [data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius
        radius_pos radius_lt_two endpoints_eq]
      exact ⟨data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        closureAngle, ⟨closureAngle, rfl⟩, rfl⟩
    obtain ⟨loopPoint, ⟨spherePoint, rfl⟩, loopPoint_eq⟩ := complex_mem
    refine ⟨spherePoint, ?_⟩
    rw [data.normalizedInverseArcPlanePath_apply]
    apply planeComplexHomeomorph.injective
    rw [planeComplexHomeomorph.apply_symm_apply]
    exact loopPoint_eq

theorem normalizedInverseArcPlaneLoopMap_range_inter_curve_eq_singleton
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq) ∩ Set.range r =
      {data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
        radius_lt_two} := by
  rw [data.normalizedInverseArcPlaneLoopMap_range_eq_path_range center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq,
    data.normalizedInverseArcPlanePath_range_inter_curve center_norm radius_pos radius_lt_two
      energy_lt_top]
  have plane_endpoints_eq :
      data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two =
        data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two := by
    exact congrArg
      (fun point : closure (complexJordanInside domains) ↦
        planeComplexHomeomorph.symm (point : ℂ)) endpoints_eq
  simp only [plane_endpoints_eq, insert_eq_of_mem, mem_singleton]

theorem normalizedInversePlaneBoundaryValue_eq_collisionEndpoint_of_mem_loopInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    {target : ℂ} (target_norm : ‖target‖ = 1)
    (value_mem : (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
      closure (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
        radius_pos radius_lt_two energy_lt_top endpoints_eq).inside) :
    (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) =
      data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
        radius_lt_two := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  have value_curve := data.normalizedInversePlaneBoundaryValue_mem_curve target_norm
  rw [loopDomains.closure_inside_eq] at value_mem
  rcases value_mem with value_inside | value_loop
  · have value_original_inside :=
      data.normalizedInverseArcPlaneLoopInside_subset_originalInside center_norm radius_pos
        radius_lt_two energy_lt_top endpoints_eq value_inside
    exact (Set.disjoint_left.mp domains.curve_disjoint_inside value_curve
      value_original_inside).elim
  · have value_intersection :
        (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) ∈
          Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
            radius_lt_two endpoints_eq) ∩ Set.range r :=
      ⟨value_loop, value_curve⟩
    rw [data.normalizedInverseArcPlaneLoopMap_range_inter_curve_eq_singleton center center_norm
      radius radius_pos radius_lt_two energy_lt_top endpoints_eq] at value_intersection
    exact value_intersection

theorem normalizedInverseArcEndpoint_collision_collapses_boundary_arc
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    (∀ (target : ℂ) (target_norm : ‖target‖ = 1), target ∈ Metric.ball center radius →
      (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) =
        data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two) ∨
    (∀ (target : ℂ) (target_norm : ‖target‖ = 1), target ∉ Metric.closedBall center radius →
      (data.normalizedInversePlaneBoundaryValue target target_norm : Plane) =
        data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two) := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  rcases data.normalizedInversePlaneCap_remainder_loopInside_alternative_of_lt_two center_norm
      radius_pos radius_lt_two energy_lt_top endpoints_eq with
    cap_inside | remainder_inside
  · left
    intro target target_norm target_mem
    apply data.normalizedInversePlaneBoundaryValue_eq_collisionEndpoint_of_mem_loopInsideClosure
      center center_norm radius radius_pos radius_lt_two energy_lt_top endpoints_eq target_norm
    rw [← cap_inside.1]
    exact data.normalizedInversePlaneBoundaryValue_mem_closure_cap target_norm target_mem
  · right
    intro target target_norm target_mem
    apply data.normalizedInversePlaneBoundaryValue_eq_collisionEndpoint_of_mem_loopInsideClosure
      center center_norm radius radius_pos radius_lt_two energy_lt_top endpoints_eq target_norm
    rw [← remainder_inside.1]
    exact data.normalizedInversePlaneBoundaryValue_mem_closure_remainder target_norm target_mem

end

end JordanInsideRiemannData

end Submission
