import Submission.CaratheodoryDiskRemainder

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable def normalizedInverseRemainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) : Set ℂ :=
  data.complexInverseMap '' normalizedDiskRemainder center radius

noncomputable def normalizedInversePlaneRemainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) : Set Plane :=
  planeComplexHomeomorph.symm '' data.normalizedInverseRemainder center radius

theorem normalizedInverseRemainder_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    (data.normalizedInverseRemainder center radius).Nonempty :=
  (normalizedDiskRemainder_nonempty center_norm radius_lt_one).image data.complexInverseMap

theorem normalizedInverseRemainder_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1) :
    IsConnected (data.normalizedInverseRemainder center radius) := by
  apply (normalizedDiskRemainder_isConnected center_norm radius_pos radius_lt_one).image
    data.complexInverseMap
  exact data.complexInverseMap_differentiable.continuousOn.mono fun _ point_mem ↦ point_mem.1

theorem normalizedInverseRemainder_subset_complexInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    data.normalizedInverseRemainder center radius ⊆ complexJordanInside domains := by
  rintro _ ⟨diskPoint, diskPoint_mem, rfl⟩
  exact data.complexInverseMap_mem_complexInside diskPoint_mem.1

theorem normalizedInversePlaneRemainder_nonempty
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    (data.normalizedInversePlaneRemainder center radius).Nonempty :=
  (data.normalizedInverseRemainder_nonempty center_norm radius_lt_one).image
    planeComplexHomeomorph.symm

theorem normalizedInversePlaneRemainder_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1) :
    IsConnected (data.normalizedInversePlaneRemainder center radius) := by
  rw [normalizedInversePlaneRemainder, planeComplexHomeomorph.symm.isConnected_image]
  exact data.normalizedInverseRemainder_isConnected center_norm radius_pos radius_lt_one

theorem normalizedInversePlaneRemainder_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    data.normalizedInversePlaneRemainder center radius ⊆ domains.inside := by
  rintro _ ⟨complexPoint, complexPoint_mem, rfl⟩
  have complexPoint_inside :=
    data.normalizedInverseRemainder_subset_complexInside center radius complexPoint_mem
  rw [complexJordanInside] at complexPoint_inside
  obtain ⟨planePoint, planePoint_inside, planePoint_eq⟩ := complexPoint_inside
  have inverse_eq : planeComplexHomeomorph.symm complexPoint = planePoint := by
    rw [← planePoint_eq]
    exact planeComplexHomeomorph.symm_apply_apply planePoint
  rw [inverse_eq]
  exact planePoint_inside

theorem basePoint_mem_normalizedInversePlaneRemainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_lt_one : radius < 1) :
    (data.basePoint : Plane) ∈ data.normalizedInversePlaneRemainder center radius := by
  have inverse_eq : data.complexInverseMap 0 = planeComplexHomeomorph data.basePoint := by
    let complexBasePoint : complexJordanInside domains :=
      ⟨planeComplexHomeomorph data.basePoint,
        ⟨data.basePoint, data.basePoint.property, rfl⟩⟩
    have inverse_map := data.complexInverseMap_map complexBasePoint
    have map_eq : data.complexMap (complexBasePoint : ℂ) = 0 := by
      change data.complexMap (planeComplexHomeomorph data.basePoint) = 0
      exact data.complexMap_planeComplex_basePoint
    rw [map_eq] at inverse_map
    exact inverse_map
  refine ⟨planeComplexHomeomorph data.basePoint, ⟨0, ?_, inverse_eq⟩, ?_⟩
  · exact ⟨mem_ball_self (by norm_num), by
      rw [mem_closedBall, dist_zero_left, center_norm]
      exact not_le.mpr radius_lt_one⟩
  · exact planeComplexHomeomorph.symm_apply_apply data.basePoint

theorem normalizedInverseRemainder_disjoint_inverseCap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    Disjoint (data.normalizedInverseRemainder center radius)
      (data.normalizedInverseCap center radius) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨remainderPoint, remainderPoint_mem, rfl⟩ capPoint_mem
  rw [data.normalizedInverseCap_eq_image] at capPoint_mem
  obtain ⟨capPoint, capPoint_mem, inverse_eq⟩ := capPoint_mem
  have source_eq := data.complexInverseMap_injOn_unitBall remainderPoint_mem.1 capPoint_mem.2
    inverse_eq.symm
  apply remainderPoint_mem.2
  rw [source_eq]
  exact Metric.ball_subset_closedBall capPoint_mem.1

theorem normalizedInversePlaneRemainder_disjoint_inversePlaneCap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    Disjoint (data.normalizedInversePlaneRemainder center radius)
      (data.normalizedInversePlaneCap center radius) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨remainderPoint, remainderPoint_mem, rfl⟩
    ⟨capPoint, capPoint_mem, plane_eq⟩
  have complex_eq : remainderPoint = capPoint := by
    apply planeComplexHomeomorph.symm.injective
    exact plane_eq.symm
  exact Set.disjoint_left.mp
    (data.normalizedInverseRemainder_disjoint_inverseCap center radius)
    remainderPoint_mem (complex_eq ▸ capPoint_mem)

theorem normalizedInverseRemainder_disjoint_extension_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInverseRemainder center radius)
      (((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨remainderPoint, remainderPoint_mem, rfl⟩
    ⟨_, ⟨angle, rfl⟩, extension_eq⟩
  have inversePoint_inside := data.complexInverseMap_mem_complexInside remainderPoint_mem.1
  rcases normalizedArcClosure_point_cases radius_lt_two angle with
    angle_left | ⟨interiorAngle, angle_interior⟩ | angle_right
  · rw [angle_left] at extension_eq
    apply data.normalizedInverseArcLeftEndpoint_not_mem_complexInside center_norm radius_pos
      radius_lt_two energy_lt_top
    change (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (normalizedArcLeftEndpointAngle radius radius_lt_two) : ℂ) ∈ complexJordanInside domains
    rw [extension_eq]
    exact inversePoint_inside
  · rw [angle_interior,
      data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top interiorAngle] at extension_eq
    have arc_mem_unit : diskCircleArc center radius interiorAngle ∈ Metric.ball (0 : ℂ) 1 :=
      diskCircleArc_mem_ball_of_mem_Ioo center_norm radius_pos radius_lt_two
        interiorAngle.property
    have arc_eq := data.complexInverseMap_injOn_unitBall arc_mem_unit remainderPoint_mem.1
      extension_eq
    apply remainderPoint_mem.2
    rw [← arc_eq, mem_closedBall]
    exact (diskCircleArc_mem_center_sphere center_norm radius_pos.le interiorAngle).le
  · rw [angle_right] at extension_eq
    apply data.normalizedInverseArcRightEndpoint_not_mem_complexInside center_norm radius_pos
      radius_lt_two energy_lt_top
    change (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (normalizedArcRightEndpointAngle radius radius_lt_two) : ℂ) ∈ complexJordanInside domains
    rw [extension_eq]
    exact inversePoint_inside

theorem normalizedInversePlaneRemainder_disjoint_loop
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Disjoint (data.normalizedInversePlaneRemainder center radius)
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨complexPoint, complexPoint_mem, rfl⟩ point_mem_loop
  have complexPoint_mem_loop : complexPoint ∈
      ((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two) := by
    rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius radius_pos
      radius_lt_two endpoints_eq]
    exact ⟨planeComplexHomeomorph.symm complexPoint, point_mem_loop,
      planeComplexHomeomorph.apply_symm_apply complexPoint⟩
  exact Set.disjoint_left.mp
    (data.normalizedInverseRemainder_disjoint_extension_range center_norm radius_pos radius_lt_two
      energy_lt_top)
    complexPoint_mem complexPoint_mem_loop

theorem originalInside_subset_cap_union_loop_union_remainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    domains.inside ⊆ data.normalizedInversePlaneCap center radius ∪
      Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq) ∪
      data.normalizedInversePlaneRemainder center radius := by
  intro point point_inside
  let complexInsidePoint : complexJordanInside domains :=
    ⟨planeComplexHomeomorph point, ⟨point, point_inside, rfl⟩⟩
  let diskPointSubtype := data.complexInsideDiskHomeomorph complexInsidePoint
  let diskPoint : ℂ := diskPointSubtype
  have diskPoint_mem_unit : diskPoint ∈ Metric.ball (0 : ℂ) 1 := diskPointSubtype.property
  have inverse_eq : data.complexInverseMap diskPoint = planeComplexHomeomorph point := by
    calc
      data.complexInverseMap diskPoint =
          (data.complexInsideDiskHomeomorph.symm diskPointSubtype : complexJordanInside domains) :=
        (data.complexInsideDiskHomeomorph_symm_coe diskPointSubtype).symm
      _ = complexInsidePoint := congrArg Subtype.val
        (data.complexInsideDiskHomeomorph.symm_apply_apply complexInsidePoint)
      _ = planeComplexHomeomorph point := rfl
  rcases lt_trichotomy (dist diskPoint center) radius with
    diskPoint_cap | diskPoint_arc | diskPoint_remainder
  · left
    left
    refine ⟨data.complexInverseMap diskPoint, ?_, ?_⟩
    · rw [data.normalizedInverseCap_eq_image]
      exact ⟨diskPoint, ⟨diskPoint_cap, diskPoint_mem_unit⟩, rfl⟩
    · rw [inverse_eq]
      exact planeComplexHomeomorph.symm_apply_apply point
  · left
    right
    have diskPoint_sphere : diskPoint ∈ Metric.sphere center radius := diskPoint_arc
    obtain ⟨angle, angle_mem, arc_eq⟩ :=
      exists_diskCircleArc_eq_of_mem_centerSphere_inter_unitBall center_norm radius_pos
        radius_lt_two ⟨diskPoint_sphere, diskPoint_mem_unit⟩
    have complex_loop : planeComplexHomeomorph point ∈
        ((↑) : closure (complexJordanInside domains) → ℂ) ''
          Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
            radius_lt_two) := by
      let interiorAngle : normalizedArcAngleSet radius := ⟨angle, angle_mem⟩
      let closureAngle := closureInclusion (normalizedArcAngleSet radius) interiorAngle
      refine ⟨data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        closureAngle, ⟨closureAngle, rfl⟩, ?_⟩
      rw [data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top interiorAngle, arc_eq, inverse_eq]
    rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius radius_pos
      radius_lt_two endpoints_eq] at complex_loop
    obtain ⟨loopPoint, loopPoint_mem, loopPoint_eq⟩ := complex_loop
    exact planeComplexHomeomorph.injective loopPoint_eq ▸ loopPoint_mem
  · right
    refine ⟨data.complexInverseMap diskPoint, ⟨diskPoint, ?_, rfl⟩, ?_⟩
    · exact ⟨diskPoint_mem_unit, by
        rw [mem_closedBall]
        exact not_le.mpr diskPoint_remainder⟩
    · rw [inverse_eq]
      exact planeComplexHomeomorph.symm_apply_apply point

theorem normalizedInversePlaneRemainder_eq_originalInside_diff_cap_union_loop
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    data.normalizedInversePlaneRemainder center radius = domains.inside \
      (data.normalizedInversePlaneCap center radius ∪
        Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
          radius_lt_two endpoints_eq)) := by
  apply Set.Subset.antisymm
  · intro point point_remainder
    refine ⟨data.normalizedInversePlaneRemainder_subset_originalInside center radius
      point_remainder, ?_⟩
    rintro (point_cap | point_loop)
    · exact Set.disjoint_left.mp
        (data.normalizedInversePlaneRemainder_disjoint_inversePlaneCap center radius)
        point_remainder point_cap
    · exact Set.disjoint_left.mp
        (data.normalizedInversePlaneRemainder_disjoint_loop center_norm radius_pos radius_lt_two
          energy_lt_top endpoints_eq)
        point_remainder point_loop
  · intro point point_mem
    rcases data.originalInside_subset_cap_union_loop_union_remainder center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq point_mem.1 with
      (point_cap | point_loop) | point_remainder
    · exact (point_mem.2 (Or.inl point_cap)).elim
    · exact (point_mem.2 (Or.inr point_loop)).elim
    · exact point_remainder

end JordanInsideRiemannData

end Submission
