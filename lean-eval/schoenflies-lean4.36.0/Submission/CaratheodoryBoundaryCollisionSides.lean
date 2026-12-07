import Submission.CaratheodoryBoundarySurjective

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable section

noncomputable def normalizedDiskRemainderWideBridge
    (center : ℂ) (radius : ℝ) (point : ℂ) : ℂ :=
  AffineMap.lineMap point (-center) ((radius + 2) / 4)

theorem normalizedDiskRemainder_antipodeNeighborhood_subset_of_lt_two
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    (_radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) ((2 - radius) / 2) ⊆
      normalizedDiskRemainder center radius := by
  intro point point_mem
  refine ⟨point_mem.1, ?_⟩
  rw [mem_closedBall]
  apply not_le.mpr
  have antipode_point : dist (-center) point < (2 - radius) / 2 := by
    simpa only [mem_ball, dist_comm] using point_mem.2
  have triangle := dist_triangle (-center) point center
  rw [antipode_dist_center center_norm] at triangle
  linarith

theorem normalizedDiskRemainderWideBridge_mem_antipodeNeighborhood
    {center point : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    normalizedDiskRemainderWideBridge center radius point ∈
      Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) ((2 - radius) / 2) := by
  have scale_pos : 0 < (radius + 2) / 4 := by linarith
  have scale_lt_one : (radius + 2) / 4 < 1 := by linarith
  constructor
  · have point_interior : point ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
      rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact point_mem
    have antipode_closed : -center ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_neg, center_norm]
    have bridge_segment : normalizedDiskRemainderWideBridge center radius point ∈
        openSegment ℝ point (-center) := by
      exact lineMap_mem_openSegment ℝ point (-center) ⟨scale_pos, scale_lt_one⟩
    have bridge_interior :=
      (convex_closedBall (0 : ℂ) 1).openSegment_interior_self_subset_interior
        point_interior antipode_closed bridge_segment
    rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at bridge_interior
    exact bridge_interior
  · rw [normalizedDiskRemainderWideBridge, mem_ball, dist_lineMap_right]
    have point_antipode_lt_two : dist point (-center) < 2 := by
      calc
        dist point (-center) ≤ dist point 0 + dist 0 (-center) := dist_triangle _ _ _
        _ < 2 := by
          rw [dist_zero_right, dist_zero_left, norm_neg, center_norm]
          have point_norm_lt : ‖point‖ < 1 := by
            simpa only [mem_ball, dist_zero_right] using point_mem
          linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - (radius + 2) / 4)]
    nlinarith [mul_lt_mul_of_pos_left point_antipode_lt_two
      (by linarith : 0 < 1 - (radius + 2) / 4)]

theorem normalizedDiskRemainder_nonempty_of_lt_two
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (normalizedDiskRemainder center radius).Nonempty := by
  let bridge := normalizedDiskRemainderWideBridge center radius 0
  have zero_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self (by norm_num)
  have bridge_mem : bridge ∈
      Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) ((2 - radius) / 2) :=
    normalizedDiskRemainderWideBridge_mem_antipodeNeighborhood center_norm radius_pos
      radius_lt_two zero_mem
  exact ⟨bridge,
    normalizedDiskRemainder_antipodeNeighborhood_subset_of_lt_two center_norm radius_pos
      radius_lt_two bridge_mem⟩

theorem normalizedDiskRemainder_segment_to_wideBridge_subset
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {point : ℂ} (point_mem : point ∈ normalizedDiskRemainder center radius) :
    segment ℝ point (normalizedDiskRemainderWideBridge center radius point) ⊆
      normalizedDiskRemainder center radius := by
  have scale_nonneg : 0 ≤ (radius + 2) / 4 := by linarith
  have scale_le_one : (radius + 2) / 4 ≤ 1 := by linarith
  have bridge_neighborhood :=
    normalizedDiskRemainderWideBridge_mem_antipodeNeighborhood center_norm radius_pos
      radius_lt_two point_mem.1
  have bridge_mem_unit : normalizedDiskRemainderWideBridge center radius point ∈
      Metric.ball (0 : ℂ) 1 := bridge_neighborhood.1
  have bridge_mem_segment : normalizedDiskRemainderWideBridge center radius point ∈
      segment ℝ point (-center) :=
    lineMap_mem_segment ℝ point (-center) ⟨scale_nonneg, scale_le_one⟩
  have nested_segment :
      segment ℝ point (normalizedDiskRemainderWideBridge center radius point) ⊆
        segment ℝ point (-center) :=
    (convex_segment point (-center)).segment_subset (left_mem_segment ℝ point (-center))
      bridge_mem_segment
  intro member member_mem
  refine ⟨(convex_ball (0 : ℂ) 1).segment_subset point_mem.1 bridge_mem_unit member_mem, ?_⟩
  have member_antipode_segment := nested_segment member_mem
  rw [segment_eq_image_lineMap] at member_antipode_segment
  obtain ⟨t, t_mem, rfl⟩ := member_antipode_segment
  rw [mem_closedBall]
  apply not_le.mpr
  have point_outside : radius < dist point center := by
    have point_not_closed := point_mem.2
    rw [mem_closedBall] at point_not_closed
    exact lt_of_not_ge point_not_closed
  have point_norm : ‖point‖ < 1 := by
    simpa only [mem_ball, dist_zero_right] using point_mem.1
  have radial_mono := norm_sub_le_norm_lineMap_antipode_sub center_norm
    point_norm t_mem.1
  exact point_outside.trans_le (by simpa only [Complex.dist_eq] using radial_mono)

theorem normalizedDiskRemainder_isPathConnected_of_lt_two
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsPathConnected (normalizedDiskRemainder center radius) := by
  rw [isPathConnected_iff]
  constructor
  · exact normalizedDiskRemainder_nonempty_of_lt_two center_norm radius_pos radius_lt_two
  · intro left left_mem right right_mem
    let leftBridge := normalizedDiskRemainderWideBridge center radius left
    let rightBridge := normalizedDiskRemainderWideBridge center radius right
    have leftBridge_neighborhood : leftBridge ∈
        Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) ((2 - radius) / 2) :=
      normalizedDiskRemainderWideBridge_mem_antipodeNeighborhood center_norm radius_pos
        radius_lt_two left_mem.1
    have rightBridge_neighborhood : rightBridge ∈
        Metric.ball (0 : ℂ) 1 ∩ Metric.ball (-center) ((2 - radius) / 2) :=
      normalizedDiskRemainderWideBridge_mem_antipodeNeighborhood center_norm radius_pos
        radius_lt_two right_mem.1
    have neighborhood_subset :=
      normalizedDiskRemainder_antipodeNeighborhood_subset_of_lt_two center_norm radius_pos
        radius_lt_two
    have left_join : JoinedIn (normalizedDiskRemainder center radius) left leftBridge :=
      JoinedIn.of_segment_subset
        (normalizedDiskRemainder_segment_to_wideBridge_subset center_norm radius_pos radius_lt_two
          left_mem)
    have bridges_join : JoinedIn (normalizedDiskRemainder center radius)
        leftBridge rightBridge :=
      JoinedIn.of_segment_subset <|
        ((convex_ball (0 : ℂ) 1).inter
          (convex_ball (-center) ((2 - radius) / 2))).segment_subset
            leftBridge_neighborhood rightBridge_neighborhood |>.trans neighborhood_subset
    have right_join : JoinedIn (normalizedDiskRemainder center radius) right rightBridge :=
      JoinedIn.of_segment_subset
        (normalizedDiskRemainder_segment_to_wideBridge_subset center_norm radius_pos radius_lt_two
          right_mem)
    exact left_join.trans (bridges_join.trans right_join.symm)

theorem normalizedDiskRemainder_isConnected_of_lt_two
    {center : ℂ} (center_norm : ‖center‖ = 1) {radius : ℝ}
    (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (normalizedDiskRemainder center radius) :=
  (normalizedDiskRemainder_isPathConnected_of_lt_two center_norm radius_pos
    radius_lt_two).isConnected

namespace JordanInsideRiemannData

theorem normalizedInversePlaneRemainder_nonempty_of_lt_two
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    (data.normalizedInversePlaneRemainder center radius).Nonempty := by
  apply Set.Nonempty.image planeComplexHomeomorph.symm
  apply Set.Nonempty.image data.complexInverseMap
  exact normalizedDiskRemainder_nonempty_of_lt_two center_norm radius_pos radius_lt_two

theorem normalizedInversePlaneRemainder_isConnected_of_lt_two
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (data.normalizedInversePlaneRemainder center radius) := by
  rw [normalizedInversePlaneRemainder, planeComplexHomeomorph.symm.isConnected_image]
  apply (normalizedDiskRemainder_isConnected_of_lt_two center_norm radius_pos
    radius_lt_two).image data.complexInverseMap
  exact data.complexInverseMap_differentiable.continuousOn.mono fun _ point_mem ↦ point_mem.1

theorem normalizedInversePlaneRemainder_loopSide_dichotomy_of_lt_two
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
      radius_pos radius_lt_two energy_lt_top endpoints_eq
    data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  have remainder_subset_complement : data.normalizedInversePlaneRemainder center radius ⊆
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq))ᶜ := by
    intro point point_remainder
    exact fun point_loop ↦ Set.disjoint_left.mp
      (data.normalizedInversePlaneRemainder_disjoint_loop center_norm radius_pos radius_lt_two
        energy_lt_top endpoints_eq) point_remainder point_loop
  have remainder_cover : data.normalizedInversePlaneRemainder center radius ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    exact remainder_subset_complement
  exact IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
    loopDomains.inside_outside_disjoint remainder_cover
    (data.normalizedInversePlaneRemainder_isConnected_of_lt_two center_norm radius_pos
      radius_lt_two).isPreconnected

theorem normalizedInversePlaneRemainder_eq_loopInside_of_cap_subset_loopOutside_of_lt_two
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (cap_subset_outside : data.normalizedInversePlaneCap center radius ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside) :
    data.normalizedInversePlaneRemainder center radius =
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside := by
  let loopMap := data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
    radius_lt_two endpoints_eq
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  have remainder_subset_inside : data.normalizedInversePlaneRemainder center radius ⊆
      loopDomains.inside := by
    rcases data.normalizedInversePlaneRemainder_loopSide_dichotomy_of_lt_two center_norm
        radius_pos radius_lt_two energy_lt_top endpoints_eq with
      remainder_inside | remainder_outside
    · exact remainder_inside
    · obtain ⟨point, point_inside⟩ := loopDomains.inside_nonempty
      have point_remainder : point ∈ data.normalizedInversePlaneRemainder center radius := by
        rw [data.normalizedInversePlaneRemainder_eq_originalInside_diff_cap_union_loop center_norm
          radius_pos radius_lt_two energy_lt_top endpoints_eq]
        refine ⟨data.normalizedInverseArcPlaneLoopInside_subset_originalInside center_norm radius_pos
          radius_lt_two energy_lt_top endpoints_eq point_inside, ?_⟩
        rintro (point_cap | point_loop)
        · exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
            (cap_subset_outside point_cap)
        · exact loopDomains.inside_subset_complement point_inside point_loop
      exact (Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
        (remainder_outside point_remainder)).elim
  apply Set.Subset.antisymm remainder_subset_inside
  intro point point_inside
  rw [data.normalizedInversePlaneRemainder_eq_originalInside_diff_cap_union_loop center_norm
    radius_pos radius_lt_two energy_lt_top endpoints_eq]
  refine ⟨data.normalizedInverseArcPlaneLoopInside_subset_originalInside center_norm radius_pos
    radius_lt_two energy_lt_top endpoints_eq point_inside, ?_⟩
  rintro (point_cap | point_loop)
  · exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
      (cap_subset_outside point_cap)
  · exact loopDomains.inside_subset_complement point_inside point_loop

theorem normalizedInversePlaneCap_remainder_loopInside_alternative_of_lt_two
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
      radius_pos radius_lt_two energy_lt_top endpoints_eq
    (data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside) ∨
      (data.normalizedInversePlaneRemainder center radius = loopDomains.inside ∧
        data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside) := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  rcases data.normalizedInversePlaneCap_eq_loopInside_or_subset_loopOutside center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq with cap_eq_inside | cap_subset_outside
  · have remainder_subset_outside : data.normalizedInversePlaneRemainder center radius ⊆
        loopDomains.outside := by
      rcases data.normalizedInversePlaneRemainder_loopSide_dichotomy_of_lt_two center_norm
          radius_pos radius_lt_two energy_lt_top endpoints_eq with
        remainder_inside | remainder_outside
      · obtain ⟨point, point_remainder⟩ :=
          data.normalizedInversePlaneRemainder_nonempty_of_lt_two center_norm radius_pos
            radius_lt_two
        have point_cap : point ∈ data.normalizedInversePlaneCap center radius :=
          cap_eq_inside.symm ▸ remainder_inside point_remainder
        exact (Set.disjoint_left.mp
          (data.normalizedInversePlaneRemainder_disjoint_inversePlaneCap center radius)
          point_remainder point_cap).elim
      · exact remainder_outside
    exact Or.inl ⟨cap_eq_inside, remainder_subset_outside⟩
  · exact Or.inr ⟨
      data.normalizedInversePlaneRemainder_eq_loopInside_of_cap_subset_loopOutside_of_lt_two
        center_norm radius_pos radius_lt_two energy_lt_top endpoints_eq cap_subset_outside,
      cap_subset_outside⟩

end JordanInsideRiemannData

end

end Submission
