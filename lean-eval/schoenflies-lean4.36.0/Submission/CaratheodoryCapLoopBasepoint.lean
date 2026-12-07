import Submission.CaratheodoryCapLoopAlternative

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem complexMap_planeComplex_basePoint
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) :
  data.complexMap (planeComplexHomeomorph data.basePoint) = 0 := by
  rw [← data.complexMap_agrees data.basePoint, data.basePoint_image]
  exact planeComplexLinearIsometry.map_zero

theorem basePoint_not_mem_normalizedInversePlaneCap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    (data.basePoint : Plane) ∉ data.normalizedInversePlaneCap center radius := by
  rintro ⟨complexPoint, complexPoint_mem, inverse_eq⟩
  have complexPoint_eq : complexPoint = planeComplexHomeomorph data.basePoint := by
    have := congrArg planeComplexHomeomorph inverse_eq
    simpa using this
  rw [data.normalizedInverseCap_eq_image] at complexPoint_mem
  obtain ⟨diskPoint, diskPoint_mem, inverseMap_eq⟩ := complexPoint_mem
  have diskPoint_mem_unit : diskPoint ∈ Metric.ball (0 : ℂ) 1 :=
    normalizedDiskCap_subset_unitBall center radius diskPoint_mem
  have diskPoint_eq_zero : diskPoint = 0 := by
    calc
      diskPoint = data.complexMap (data.complexInverseMap diskPoint) :=
        (data.complexMap_inverse diskPoint diskPoint_mem_unit).symm
      _ = data.complexMap complexPoint := congrArg data.complexMap inverseMap_eq
      _ = data.complexMap (planeComplexHomeomorph data.basePoint) :=
        congrArg data.complexMap complexPoint_eq
      _ = 0 := data.complexMap_planeComplex_basePoint
  have one_lt_radius : (1 : ℝ) < radius := by
    have center_ball := normalizedDiskCap_subset_centerBall center radius diskPoint_mem
    rw [diskPoint_eq_zero, mem_ball, dist_zero_left, center_norm] at center_ball
    exact center_ball
  linarith

theorem basePoint_not_mem_normalizedInverseArcPlaneLoop
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    (data.basePoint : Plane) ∉ Set.range
      (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq) := by
  intro basePoint_mem
  have complex_mem : planeComplexHomeomorph data.basePoint ∈
      ((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two) := by
    rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius radius_pos
      radius_lt_two endpoints_eq]
    exact ⟨data.basePoint, basePoint_mem, rfl⟩
  obtain ⟨_, ⟨angle, rfl⟩, extension_eq⟩ := complex_mem
  have complexBasePoint_mem : planeComplexHomeomorph data.basePoint ∈
      complexJordanInside domains := ⟨data.basePoint, data.basePoint.property, rfl⟩
  rcases normalizedArcClosure_point_cases radius_lt_two angle with
    angle_left | ⟨interiorAngle, angle_interior⟩ | angle_right
  · rw [angle_left] at extension_eq
    apply data.normalizedInverseArcLeftEndpoint_not_mem_complexInside center_norm radius_pos
      radius_lt_two energy_lt_top
    change (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (normalizedArcLeftEndpointAngle radius radius_lt_two) : ℂ) ∈ complexJordanInside domains
    rw [extension_eq]
    exact complexBasePoint_mem
  · rw [angle_interior,
      data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top interiorAngle] at extension_eq
    have arc_mem_unit : diskCircleArc center radius interiorAngle ∈ Metric.ball (0 : ℂ) 1 :=
      diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two
        interiorAngle.property
    have arc_eq_zero : diskCircleArc center radius interiorAngle = 0 := by
      calc
        diskCircleArc center radius interiorAngle =
            data.complexMap (data.complexInverseMap
              (diskCircleArc center radius interiorAngle)) :=
          (data.complexMap_inverse _ arc_mem_unit).symm
        _ = data.complexMap (planeComplexHomeomorph data.basePoint) :=
          congrArg data.complexMap extension_eq
        _ = 0 := data.complexMap_planeComplex_basePoint
    have arc_sphere := diskCircleArc_mem_center_sphere center_norm radius_pos.le interiorAngle
    rw [arc_eq_zero, mem_sphere, dist_zero_left, center_norm] at arc_sphere
    linarith
  · rw [angle_right] at extension_eq
    apply data.normalizedInverseArcRightEndpoint_not_mem_complexInside center_norm radius_pos
      radius_lt_two energy_lt_top
    change (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (normalizedArcRightEndpointAngle radius radius_lt_two) : ℂ) ∈ complexJordanInside domains
    rw [extension_eq]
    exact complexBasePoint_mem

theorem basePoint_normalizedInverseArcPlaneLoopSide_dichotomy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
      radius_pos radius_lt_two energy_lt_top endpoints_eq
    (data.basePoint : Plane) ∈ loopDomains.inside ∨
      (data.basePoint : Plane) ∈ loopDomains.outside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  change (data.basePoint : Plane) ∈ loopDomains.inside ∨
    (data.basePoint : Plane) ∈ loopDomains.outside
  have basePoint_complement : (data.basePoint : Plane) ∈
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq))ᶜ :=
    data.basePoint_not_mem_normalizedInverseArcPlaneLoop center_norm radius_pos radius_lt_one
      radius_lt_two energy_lt_top endpoints_eq
  rw [loopDomains.complement_eq] at basePoint_complement
  exact basePoint_complement

theorem basePoint_mem_loopOutside_of_normalizedInversePlaneCap_eq_loopInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (cap_eq_inside : data.normalizedInversePlaneCap center radius =
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside) :
    (data.basePoint : Plane) ∈
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside := by
  rcases data.basePoint_normalizedInverseArcPlaneLoopSide_dichotomy center_norm radius_pos
      radius_lt_one radius_lt_two energy_lt_top endpoints_eq with
    basePoint_inside | basePoint_outside
  · exfalso
    apply data.basePoint_not_mem_normalizedInversePlaneCap center_norm radius_lt_one
    rw [cap_eq_inside]
    exact basePoint_inside
  · exact basePoint_outside

theorem normalizedInversePlaneCap_subset_loopOutside_of_basePoint_mem_loopInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (basePoint_inside : (data.basePoint : Plane) ∈
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside) :
    data.normalizedInversePlaneCap center radius ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside := by
  rcases data.normalizedInversePlaneCap_eq_loopInside_or_subset_loopOutside center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq with
    cap_eq_inside | cap_subset_outside
  · exfalso
    apply data.basePoint_not_mem_normalizedInversePlaneCap center_norm radius_lt_one
    rw [cap_eq_inside]
    exact basePoint_inside
  · exact cap_subset_outside

end JordanInsideRiemannData

end Submission
