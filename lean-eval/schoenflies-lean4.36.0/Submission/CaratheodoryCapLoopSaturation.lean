import Submission.CaratheodoryCapLoopInside

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem planeComplex_image_normalizedInversePlaneCap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    planeComplexHomeomorph '' data.normalizedInversePlaneCap center radius =
      data.normalizedInverseCap center radius := by
  ext point
  simp [normalizedInversePlaneCap]

theorem normalizedInversePlaneCap_frontier_disjoint_loopInside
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
    Disjoint (frontier (data.normalizedInversePlaneCap center radius)) loopDomains.inside := by
  let loopMap := data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
    radius_lt_two endpoints_eq
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  change Disjoint (frontier (data.normalizedInversePlaneCap center radius)) loopDomains.inside
  apply Set.disjoint_left.mpr
  intro point point_frontier point_loopInside
  have complex_frontier : planeComplexHomeomorph point ∈
      frontier (data.normalizedInverseCap center radius) := by
    have image_mem : planeComplexHomeomorph point ∈
        planeComplexHomeomorph '' frontier (data.normalizedInversePlaneCap center radius) :=
      ⟨point, point_frontier, rfl⟩
    rw [planeComplexHomeomorph.image_frontier,
      data.planeComplex_image_normalizedInversePlaneCap center radius] at image_mem
    exact image_mem
  have point_originalInside :=
    data.normalizedInverseArcPlaneLoopInside_subset_originalInside center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq point_loopInside
  have complex_inside : planeComplexHomeomorph point ∈ complexJordanInside domains :=
    ⟨point, point_originalInside, rfl⟩
  have complex_arc : planeComplexHomeomorph point ∈
      Set.range (fun angle : normalizedArcAngleSet radius ↦
        (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle : ℂ)) := by
    rw [← data.normalizedInverseCap_relative_frontier_eq_normalizedInverseArcMap_range
      center_norm radius_pos radius_lt_two]
    exact ⟨complex_frontier, complex_inside⟩
  obtain ⟨angle, angle_eq⟩ := complex_arc
  have complex_loop : planeComplexHomeomorph point ∈
      ((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two) := by
    refine ⟨data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (closureInclusion (normalizedArcAngleSet radius) angle), ⟨_, rfl⟩, ?_⟩
    exact (data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
      energy_lt_top angle).trans angle_eq
  have point_loop : point ∈ Set.range loopMap := by
    rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius radius_pos
      radius_lt_two endpoints_eq] at complex_loop
    obtain ⟨loopPoint, loopPoint_mem, loopPoint_eq⟩ := complex_loop
    have loopPoint_point : loopPoint = point :=
      planeComplexHomeomorph.injective loopPoint_eq
    exact loopPoint_point ▸ loopPoint_mem
  exact loopDomains.inside_subset_complement point_loopInside point_loop

theorem normalizedInversePlaneCap_eq_loopInside_of_subset
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (cap_subset :
      data.normalizedInversePlaneCap center radius ⊆
        (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
          radius_lt_two energy_lt_top endpoints_eq).inside) :
    data.normalizedInversePlaneCap center radius =
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside := by
  let cap := data.normalizedInversePlaneCap center radius
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  change cap = loopDomains.inside
  apply Set.Subset.antisymm cap_subset
  have frontier_disjoint : Disjoint (frontier cap) loopDomains.inside :=
    data.normalizedInversePlaneCap_frontier_disjoint_loopInside center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq
  have inside_cover : loopDomains.inside ⊆ cap ∪ (closure cap)ᶜ := by
    intro point point_inside
    by_cases point_cap : point ∈ cap
    · exact Or.inl point_cap
    · right
      intro point_closure
      have point_frontier : point ∈ frontier cap := by
        rw [(data.normalizedInversePlaneCap_isOpen center radius).frontier_eq]
        exact ⟨point_closure, point_cap⟩
      exact Set.disjoint_left.mp frontier_disjoint point_frontier point_inside
  have cap_nonempty := data.normalizedInversePlaneCap_isConnected center_norm radius_pos
    radius_lt_two |>.nonempty
  exact loopDomains.inside_isConnected.isPreconnected.subset_left_of_subset_union
    (data.normalizedInversePlaneCap_isOpen center radius) isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun _ point_cap point_not_closure ↦ point_not_closure (subset_closure point_cap))
    inside_cover
    ⟨Classical.choose cap_nonempty, cap_subset cap_nonempty.choose_spec,
      cap_nonempty.choose_spec⟩

end JordanInsideRiemannData

end Submission
