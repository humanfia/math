import Submission.CaratheodoryCrosscutCapSide
import Submission.CaratheodoryRemainderTransport

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

noncomputable section

theorem normalizedArcClosurePath_surjective (radius : ℝ) (radius_lt_two : radius < 2) :
    Surjective (normalizedArcClosurePath radius radius_lt_two) := by
  intro angle
  have angle_mem : (angle : ℝ) ∈
      Set.Icc (-diskCircleHalfAngle radius) (diskCircleHalfAngle radius) := by
    simpa only [closure_normalizedArcAngleSet radius_lt_two] using angle.property
  have halfAngle_pos := diskCircleHalfAngle_pos radius_lt_two
  let parameter : unitInterval :=
    ⟨((angle : ℝ) + diskCircleHalfAngle radius) /
        (2 * diskCircleHalfAngle radius), by
      constructor
      · exact div_nonneg (by nlinarith [angle_mem.1]) (by positivity)
      · apply (div_le_iff₀ (by positivity)).2
        nlinarith [angle_mem.2]⟩
  refine ⟨parameter, Subtype.ext ?_⟩
  dsimp [parameter]
  field_simp
  ring

namespace JordanDomainData

theorem inside_subset_inside_of_range_subset_closure_inside
    {outerMap innerMap : UnitSphere → Plane}
    (outerDomains : JordanDomainData outerMap) (innerDomains : JordanDomainData innerMap)
    (range_subset : Set.range innerMap ⊆ closure outerDomains.inside) :
    innerDomains.inside ⊆ outerDomains.inside := by
  have outside_disjoint_range : Disjoint outerDomains.outside (Set.range innerMap) := by
    apply Set.disjoint_left.mpr
    intro point point_outside point_innerCurve
    have point_closure := range_subset point_innerCurve
    rw [outerDomains.closure_inside_eq] at point_closure
    rcases point_closure with point_inside | point_outerCurve
    · exact Set.disjoint_left.mp outerDomains.inside_outside_disjoint point_inside point_outside
    · exact outerDomains.outside_subset_complement point_outside point_outerCurve
  have outside_subset_innerOutside : outerDomains.outside ⊆ innerDomains.outside := by
    have outside_subset_complement : outerDomains.outside ⊆ (Set.range innerMap)ᶜ := by
      intro point point_outside point_innerCurve
      exact Set.disjoint_left.mp outside_disjoint_range point_outside point_innerCurve
    have outside_cover : outerDomains.outside ⊆
        innerDomains.inside ∪ innerDomains.outside := by
      rw [← innerDomains.complement_eq]
      exact outside_subset_complement
    rcases IsPreconnected.subset_or_subset innerDomains.inside_isOpen
        innerDomains.outside_isOpen innerDomains.inside_outside_disjoint outside_cover
        outerDomains.outside_isConnected.isPreconnected with
      outside_inside | outside_outside
    · exact (outerDomains.outside_not_isBounded
        (innerDomains.inside_isBounded.subset outside_inside)).elim
    · exact outside_outside
  have outerCurve_diff_innerCurve_subset_innerOutside :
      Set.range outerMap \ Set.range innerMap ⊆ innerDomains.outside := by
    intro point point_mem
    have point_outerOutsideClosure : point ∈ closure outerDomains.outside := by
      apply frontier_subset_closure
      rw [outerDomains.frontier_outside]
      exact point_mem.1
    have point_innerOutsideClosure : point ∈ closure innerDomains.outside :=
      closure_mono outside_subset_innerOutside point_outerOutsideClosure
    rw [innerDomains.closure_outside_eq] at point_innerOutsideClosure
    exact point_innerOutsideClosure.resolve_right point_mem.2
  intro point point_innerInside
  have point_not_innerCurve : point ∉ Set.range innerMap :=
    innerDomains.inside_subset_complement point_innerInside
  have point_not_outerOutside : point ∉ outerDomains.outside := by
    intro point_outerOutside
    exact Set.disjoint_left.mp innerDomains.inside_outside_disjoint point_innerInside
      (outside_subset_innerOutside point_outerOutside)
  have point_not_outerCurve : point ∉ Set.range outerMap := by
    intro point_outerCurve
    exact Set.disjoint_left.mp innerDomains.inside_outside_disjoint point_innerInside
      (outerCurve_diff_innerCurve_subset_innerOutside ⟨point_outerCurve, point_not_innerCurve⟩)
  have point_outerComplement : point ∈ (Set.range outerMap)ᶜ := point_not_outerCurve
  rw [outerDomains.complement_eq] at point_outerComplement
  exact point_outerComplement.resolve_right point_not_outerOutside

end JordanDomainData

namespace JordanInsideRiemannData

theorem normalizedInverseArcPlanePath_range_subset_originalInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
      radius_lt_two energy_lt_top) ⊆ closure domains.inside := by
  rintro point ⟨parameter, rfl⟩
  have complex_closure :
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (normalizedArcClosurePath radius radius_lt_two parameter) : ℂ) ∈
        closure (complexJordanInside domains) :=
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      (normalizedArcClosurePath radius radius_lt_two parameter)).property
  change _ ∈ closure (planeComplexHomeomorph '' domains.inside) at complex_closure
  rw [← planeComplexHomeomorph.image_closure] at complex_closure
  obtain ⟨sourcePoint, sourcePoint_mem, sourcePoint_eq⟩ := complex_closure
  rw [data.normalizedInverseArcPlanePath_apply center center_norm radius radius_pos radius_lt_two
    energy_lt_top]
  have sourcePoint_eq_plane : sourcePoint = planeComplexHomeomorph.symm
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        (normalizedArcClosurePath radius radius_lt_two parameter) : ℂ) := by
    apply planeComplexHomeomorph.injective
    rw [sourcePoint_eq, planeComplexHomeomorph.apply_symm_apply]
  exact sourcePoint_eq_plane ▸ sourcePoint_mem

theorem normalizedInversePlaneRemainder_disjoint_inverseArcPlanePath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInversePlaneRemainder center radius)
      (Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨complexPoint, complexPoint_mem_remainder, rfl⟩ ⟨parameter, path_eq⟩
  apply Set.disjoint_left.mp
    (data.normalizedInverseRemainder_disjoint_extension_range center_norm radius_pos radius_lt_two
      energy_lt_top) complexPoint_mem_remainder
  let extensionPoint := data.normalizedInverseArcExtension center center_norm radius radius_pos
    radius_lt_two (normalizedArcClosurePath radius radius_lt_two parameter)
  refine ⟨extensionPoint, ⟨normalizedArcClosurePath radius radius_lt_two parameter, rfl⟩, ?_⟩
  apply planeComplexHomeomorph.symm.injective
  exact (data.normalizedInverseArcPlanePath_apply center center_norm radius radius_pos radius_lt_two
    energy_lt_top parameter).symm.trans path_eq

theorem normalizedInversePlaneRemainder_disjoint_boundary_of_range_subset_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ)
    {boundary : Set Plane} (boundary_subset_curve : boundary ⊆ Set.range r) :
    Disjoint (data.normalizedInversePlaneRemainder center radius) boundary :=
  domains.curve_disjoint_inside.symm.mono
    (data.normalizedInversePlaneRemainder_subset_originalInside center radius)
    boundary_subset_curve

theorem originalInside_subset_cap_union_inverseArcPath_union_remainder
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    domains.inside ⊆ data.normalizedInversePlaneCap center radius ∪
      Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top) ∪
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
    let interiorAngle : normalizedArcAngleSet radius := ⟨angle, angle_mem⟩
    let closureAngle := closureInclusion (normalizedArcAngleSet radius) interiorAngle
    obtain ⟨parameter, parameter_eq⟩ :=
      normalizedArcClosurePath_surjective radius radius_lt_two closureAngle
    refine ⟨parameter, ?_⟩
    apply planeComplexHomeomorph.injective
    rw [data.normalizedInverseArcPlanePath_apply center center_norm radius radius_pos radius_lt_two
      energy_lt_top, parameter_eq,
      data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top interiorAngle, arc_eq, inverse_eq,
      planeComplexHomeomorph.apply_symm_apply]
  · right
    refine ⟨data.complexInverseMap diskPoint, ⟨diskPoint, ?_, rfl⟩, ?_⟩
    · exact ⟨diskPoint_mem_unit, by
        rw [mem_closedBall]
        exact not_le.mpr diskPoint_remainder⟩
    · rw [inverse_eq]
      exact planeComplexHomeomorph.symm_apply_apply point

theorem normalizedInversePlaneCap_frontier_disjoint_crosscutInside
    {r loopMap : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (loopDomains : JordanDomainData loopMap)
    (arc_subset_loop :
      Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top) ⊆ Set.range loopMap)
    (loopInside_subset_originalInside : loopDomains.inside ⊆ domains.inside) :
    Disjoint (frontier (data.normalizedInversePlaneCap center radius))
      loopDomains.inside := by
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
  have complex_inside : planeComplexHomeomorph point ∈ complexJordanInside domains :=
    ⟨point, loopInside_subset_originalInside point_loopInside, rfl⟩
  have complex_arc : planeComplexHomeomorph point ∈
      Set.range (fun angle : normalizedArcAngleSet radius ↦
        (data.normalizedInverseArcMap center center_norm radius radius_pos radius_lt_two angle :
          ℂ)) := by
    rw [← data.normalizedInverseCap_relative_frontier_eq_normalizedInverseArcMap_range
      center_norm radius_pos radius_lt_two]
    exact ⟨complex_frontier, complex_inside⟩
  obtain ⟨angle, angle_eq⟩ := complex_arc
  let closureAngle := closureInclusion (normalizedArcAngleSet radius) angle
  obtain ⟨parameter, parameter_eq⟩ :=
    normalizedArcClosurePath_surjective radius radius_lt_two closureAngle
  have point_arc : point ∈ Set.range
      (data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
        energy_lt_top) := by
    refine ⟨parameter, ?_⟩
    apply planeComplexHomeomorph.injective
    rw [data.normalizedInverseArcPlanePath_apply center center_norm radius radius_pos radius_lt_two
      energy_lt_top, parameter_eq,
      data.coe_normalizedInverseArcExtension_interior center_norm radius_pos radius_lt_two
        energy_lt_top angle, planeComplexHomeomorph.apply_symm_apply]
    exact angle_eq
  exact loopDomains.inside_subset_complement point_loopInside (arc_subset_loop point_arc)

theorem normalizedInversePlaneCap_eq_crosscutInside_of_subset
    {r loopMap : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (loopDomains : JordanDomainData loopMap)
    (arc_subset_loop :
      Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top) ⊆ Set.range loopMap)
    (loopInside_subset_originalInside : loopDomains.inside ⊆ domains.inside)
    (cap_subset : data.normalizedInversePlaneCap center radius ⊆ loopDomains.inside) :
    data.normalizedInversePlaneCap center radius = loopDomains.inside := by
  let cap := data.normalizedInversePlaneCap center radius
  change cap = loopDomains.inside
  apply Set.Subset.antisymm cap_subset
  have frontier_disjoint : Disjoint (frontier cap) loopDomains.inside :=
    data.normalizedInversePlaneCap_frontier_disjoint_crosscutInside center_norm radius_pos
      radius_lt_two energy_lt_top loopDomains arc_subset_loop loopInside_subset_originalInside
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
  have cap_nonempty :=
    (data.normalizedInversePlaneCap_isConnected center_norm radius_pos radius_lt_two).nonempty
  exact loopDomains.inside_isConnected.isPreconnected.subset_left_of_subset_union
    (data.normalizedInversePlaneCap_isOpen center radius) isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun _ point_cap point_not_closure ↦
      point_not_closure (subset_closure point_cap))
    inside_cover
    ⟨Classical.choose cap_nonempty, cap_subset cap_nonempty.choose_spec,
      cap_nonempty.choose_spec⟩

theorem normalizedInversePlaneRemainder_crosscutSide_dichotomy
    {r loopMap : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (loopDomains : JordanDomainData loopMap)
    (remainder_disjoint_loop :
      Disjoint (data.normalizedInversePlaneRemainder center radius) (Set.range loopMap)) :
    data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside := by
  have remainder_subset_complement : data.normalizedInversePlaneRemainder center radius ⊆
      (Set.range loopMap)ᶜ := by
    intro point point_remainder point_loop
    exact Set.disjoint_left.mp remainder_disjoint_loop point_remainder point_loop
  have remainder_cover : data.normalizedInversePlaneRemainder center radius ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    exact remainder_subset_complement
  exact IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
    loopDomains.inside_outside_disjoint remainder_cover
    (data.normalizedInversePlaneRemainder_isConnected center_norm radius_pos
      radius_lt_one).isPreconnected

theorem normalizedInversePlaneCap_remainder_crosscutInside_alternative
    {r loopMap : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (loopDomains : JordanDomainData loopMap)
    (arc_subset_loop :
      Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top) ⊆ Set.range loopMap)
    (loopInside_subset_originalInside : loopDomains.inside ⊆ domains.inside)
    (cap_disjoint_loop :
      Disjoint (data.normalizedInversePlaneCap center radius) (Set.range loopMap))
    (remainder_disjoint_loop :
      Disjoint (data.normalizedInversePlaneRemainder center radius) (Set.range loopMap)) :
    (data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.outside) ∨
      (data.normalizedInversePlaneRemainder center radius = loopDomains.inside ∧
        data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.inside) := by
  rcases data.normalizedInversePlaneCap_jordanSide_dichotomy center_norm radius_pos radius_lt_two
      loopDomains cap_disjoint_loop with cap_inside | cap_outside
  · have cap_eq_inside :=
      data.normalizedInversePlaneCap_eq_crosscutInside_of_subset center_norm radius_pos
        radius_lt_two energy_lt_top loopDomains arc_subset_loop loopInside_subset_originalInside
        cap_inside
    have remainder_outside : data.normalizedInversePlaneRemainder center radius ⊆
        loopDomains.outside := by
      rcases data.normalizedInversePlaneRemainder_crosscutSide_dichotomy center_norm radius_pos
          radius_lt_one loopDomains remainder_disjoint_loop with
        remainder_inside | remainder_outside
      · obtain ⟨point, point_remainder⟩ :=
          data.normalizedInversePlaneRemainder_nonempty center_norm radius_lt_one
        have point_cap : point ∈ data.normalizedInversePlaneCap center radius := by
          rw [cap_eq_inside]
          exact remainder_inside point_remainder
        exact (Set.disjoint_left.mp
          (data.normalizedInversePlaneRemainder_disjoint_inversePlaneCap center radius)
          point_remainder point_cap).elim
      · exact remainder_outside
    exact Or.inl ⟨cap_eq_inside, remainder_outside,
      remainder_outside (data.basePoint_mem_normalizedInversePlaneRemainder center_norm
        radius_lt_one)⟩
  · have remainder_inside : data.normalizedInversePlaneRemainder center radius ⊆
        loopDomains.inside := by
      rcases data.normalizedInversePlaneRemainder_crosscutSide_dichotomy center_norm radius_pos
          radius_lt_one loopDomains remainder_disjoint_loop with
        remainder_inside | remainder_outside
      · exact remainder_inside
      · obtain ⟨point, point_inside⟩ := loopDomains.inside_nonempty
        have point_originalInside := loopInside_subset_originalInside point_inside
        rcases data.originalInside_subset_cap_union_inverseArcPath_union_remainder center_norm
            radius_pos radius_lt_two energy_lt_top point_originalInside with
          (point_cap | point_arc) | point_remainder
        · exact (Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
            (cap_outside point_cap)).elim
        · exact (loopDomains.inside_subset_complement point_inside
            (arc_subset_loop point_arc)).elim
        · exact (Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
            (remainder_outside point_remainder)).elim
    have remainder_eq_inside : data.normalizedInversePlaneRemainder center radius =
        loopDomains.inside := by
      apply Set.Subset.antisymm remainder_inside
      intro point point_inside
      have point_originalInside := loopInside_subset_originalInside point_inside
      rcases data.originalInside_subset_cap_union_inverseArcPath_union_remainder center_norm
          radius_pos radius_lt_two energy_lt_top point_originalInside with
        (point_cap | point_arc) | point_remainder
      · exact (Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
          (cap_outside point_cap)).elim
      · exact (loopDomains.inside_subset_complement point_inside
          (arc_subset_loop point_arc)).elim
      · exact point_remainder
    exact Or.inr ⟨remainder_eq_inside, cap_outside,
      remainder_inside (data.basePoint_mem_normalizedInversePlaneRemainder center_norm
        radius_lt_one)⟩

namespace NormalizedInverseArcBoundaryParameters

theorem rightCrosscut_range_subset_originalInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (parameters.rightBoundaryCrosscut energy_lt_top).sphereMap ⊆
      closure domains.inside := by
  rw [(parameters.rightBoundaryCrosscut energy_lt_top).range_sphereMap,
    (parameters.rightBoundaryCrosscut energy_lt_top).range_loopPath]
  apply Set.union_subset
  · exact data.normalizedInverseArcPlanePath_range_subset_originalInsideClosure center_norm
      radius_pos radius_lt_two energy_lt_top
  · intro point point_boundary
    rw [domains.closure_inside_eq]
    exact Or.inr (parameters.rightToLeftBoundaryPath_range_subset_curve point_boundary)

theorem leftCrosscut_range_subset_originalInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Set.range (parameters.leftBoundaryCrosscut energy_lt_top).sphereMap ⊆
      closure domains.inside := by
  rw [(parameters.leftBoundaryCrosscut energy_lt_top).range_sphereMap,
    (parameters.leftBoundaryCrosscut energy_lt_top).range_loopPath]
  apply Set.union_subset
  · exact data.normalizedInverseArcPlanePath_range_subset_originalInsideClosure center_norm
      radius_pos radius_lt_two energy_lt_top
  · intro point point_boundary
    rw [domains.closure_inside_eq]
    exact Or.inr (parameters.leftToRightBoundaryPath_symm_range_subset_curve point_boundary)

theorem rightCrosscutInside_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (parameters.rightCrosscutJordanDomainData energy_lt_top).inside ⊆ domains.inside :=
  domains.inside_subset_inside_of_range_subset_closure_inside
    (parameters.rightCrosscutJordanDomainData energy_lt_top)
    (parameters.rightCrosscut_range_subset_originalInsideClosure energy_lt_top)

theorem leftCrosscutInside_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (parameters.leftCrosscutJordanDomainData energy_lt_top).inside ⊆ domains.inside :=
  domains.inside_subset_inside_of_range_subset_closure_inside
    (parameters.leftCrosscutJordanDomainData energy_lt_top)
    (parameters.leftCrosscut_range_subset_originalInsideClosure energy_lt_top)

theorem normalizedInversePlaneRemainder_disjoint_rightCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInversePlaneRemainder center radius)
      (Set.range (parameters.rightBoundaryCrosscut energy_lt_top).sphereMap) := by
  rw [(parameters.rightBoundaryCrosscut energy_lt_top).range_sphereMap,
    (parameters.rightBoundaryCrosscut energy_lt_top).range_loopPath]
  apply Disjoint.union_right
  · exact data.normalizedInversePlaneRemainder_disjoint_inverseArcPlanePath center_norm
      radius_pos radius_lt_two energy_lt_top
  · exact data.normalizedInversePlaneRemainder_disjoint_boundary_of_range_subset_curve
      center radius parameters.rightToLeftBoundaryPath_range_subset_curve

theorem normalizedInversePlaneRemainder_disjoint_leftCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInversePlaneRemainder center radius)
      (Set.range (parameters.leftBoundaryCrosscut energy_lt_top).sphereMap) := by
  rw [(parameters.leftBoundaryCrosscut energy_lt_top).range_sphereMap,
    (parameters.leftBoundaryCrosscut energy_lt_top).range_loopPath]
  apply Disjoint.union_right
  · exact data.normalizedInversePlaneRemainder_disjoint_inverseArcPlanePath center_norm
      radius_pos radius_lt_two energy_lt_top
  · exact data.normalizedInversePlaneRemainder_disjoint_boundary_of_range_subset_curve
      center radius parameters.leftToRightBoundaryPath_symm_range_subset_curve

theorem normalizedInversePlaneCap_remainder_rightCrosscutInside_alternative
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} (radius_lt_one : radius < 1)
    {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    let loopDomains := parameters.rightCrosscutJordanDomainData energy_lt_top
    (data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.outside) ∨
      (data.normalizedInversePlaneRemainder center radius = loopDomains.inside ∧
        data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.inside) := by
  apply data.normalizedInversePlaneCap_remainder_crosscutInside_alternative center_norm radius_pos
    radius_lt_one radius_lt_two energy_lt_top
  · rw [(parameters.rightBoundaryCrosscut energy_lt_top).range_sphereMap,
      (parameters.rightBoundaryCrosscut energy_lt_top).range_loopPath]
    exact Set.subset_union_left
  · exact parameters.rightCrosscutInside_subset_originalInside energy_lt_top
  · exact parameters.normalizedInversePlaneCap_disjoint_rightCrosscut energy_lt_top
  · exact parameters.normalizedInversePlaneRemainder_disjoint_rightCrosscut energy_lt_top

theorem normalizedInversePlaneCap_remainder_leftCrosscutInside_alternative
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} (radius_lt_one : radius < 1)
    {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    let loopDomains := parameters.leftCrosscutJordanDomainData energy_lt_top
    (data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.outside) ∨
      (data.normalizedInversePlaneRemainder center radius = loopDomains.inside ∧
        data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.inside) := by
  apply data.normalizedInversePlaneCap_remainder_crosscutInside_alternative center_norm radius_pos
    radius_lt_one radius_lt_two energy_lt_top
  · rw [(parameters.leftBoundaryCrosscut energy_lt_top).range_sphereMap,
      (parameters.leftBoundaryCrosscut energy_lt_top).range_loopPath]
    exact Set.subset_union_left
  · exact parameters.leftCrosscutInside_subset_originalInside energy_lt_top
  · exact parameters.normalizedInversePlaneCap_disjoint_leftCrosscut energy_lt_top
  · exact parameters.normalizedInversePlaneRemainder_disjoint_leftCrosscut energy_lt_top

theorem normalizedInversePlaneCap_remainder_crosscutInside_alternatives
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} (radius_lt_one : radius < 1)
    {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    ((data.normalizedInversePlaneCap center radius =
          (parameters.rightCrosscutJordanDomainData energy_lt_top).inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆
          (parameters.rightCrosscutJordanDomainData energy_lt_top).outside ∧
        (data.basePoint : Plane) ∈
          (parameters.rightCrosscutJordanDomainData energy_lt_top).outside) ∨
      (data.normalizedInversePlaneRemainder center radius =
          (parameters.rightCrosscutJordanDomainData energy_lt_top).inside ∧
        data.normalizedInversePlaneCap center radius ⊆
          (parameters.rightCrosscutJordanDomainData energy_lt_top).outside ∧
        (data.basePoint : Plane) ∈
          (parameters.rightCrosscutJordanDomainData energy_lt_top).inside)) ∧
    ((data.normalizedInversePlaneCap center radius =
          (parameters.leftCrosscutJordanDomainData energy_lt_top).inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆
          (parameters.leftCrosscutJordanDomainData energy_lt_top).outside ∧
        (data.basePoint : Plane) ∈
          (parameters.leftCrosscutJordanDomainData energy_lt_top).outside) ∨
      (data.normalizedInversePlaneRemainder center radius =
          (parameters.leftCrosscutJordanDomainData energy_lt_top).inside ∧
        data.normalizedInversePlaneCap center radius ⊆
          (parameters.leftCrosscutJordanDomainData energy_lt_top).outside ∧
        (data.basePoint : Plane) ∈
          (parameters.leftCrosscutJordanDomainData energy_lt_top).inside)) :=
  ⟨parameters.normalizedInversePlaneCap_remainder_rightCrosscutInside_alternative radius_lt_one
      energy_lt_top,
    parameters.normalizedInversePlaneCap_remainder_leftCrosscutInside_alternative radius_lt_one
      energy_lt_top⟩

end NormalizedInverseArcBoundaryParameters

end JordanInsideRiemannData

end

end Submission
