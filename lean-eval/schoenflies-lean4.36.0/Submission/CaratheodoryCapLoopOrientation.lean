import Submission.CaratheodoryCapLoopSide

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcPlaneLoopMap_range_subset_originalInsideClosure
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
      radius_lt_two endpoints_eq) ⊆ closure domains.inside := by
  intro point point_mem
  have complex_mem : planeComplexHomeomorph point ∈
      ((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two) := by
    rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius radius_pos
      radius_lt_two endpoints_eq]
    exact ⟨point, point_mem, rfl⟩
  obtain ⟨extensionPoint, _, extension_eq⟩ := complex_mem
  have complex_closure : planeComplexHomeomorph point ∈ closure (complexJordanInside domains) :=
    extension_eq ▸ extensionPoint.property
  rw [complexJordanInside, ← planeComplexHomeomorph.image_closure] at complex_closure
  obtain ⟨sourcePoint, sourcePoint_mem, sourcePoint_eq⟩ := complex_closure
  exact planeComplexHomeomorph.injective sourcePoint_eq ▸ sourcePoint_mem

theorem originalOutside_disjoint_normalizedInverseArcPlaneLoop
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radius : ℝ) (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Disjoint domains.outside
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq)) := by
  apply Set.disjoint_left.mpr
  intro point point_outside point_loop
  have point_closure :=
    data.normalizedInverseArcPlaneLoopMap_range_subset_originalInsideClosure center center_norm
      radius radius_pos radius_lt_two endpoints_eq point_loop
  rw [domains.closure_inside_eq] at point_closure
  rcases point_closure with point_inside | point_curve
  · exact Set.disjoint_left.mp domains.inside_outside_disjoint point_inside point_outside
  · exact domains.outside_subset_complement point_outside point_curve

theorem originalOutside_subset_normalizedInverseArcPlaneLoopOutside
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
    domains.outside ⊆ loopDomains.outside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  have outside_subset_complement : domains.outside ⊆
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq))ᶜ := by
    intro point point_mem
    exact fun point_loop ↦ Set.disjoint_left.mp
      (data.originalOutside_disjoint_normalizedInverseArcPlaneLoop center center_norm radius
        radius_pos radius_lt_two endpoints_eq) point_mem point_loop
  have outside_cover : domains.outside ⊆ loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    exact outside_subset_complement
  rcases IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
      loopDomains.inside_outside_disjoint outside_cover domains.outside_isConnected.isPreconnected with
    outside_inside | outside_outside
  · exact (domains.outside_not_isBounded
      (loopDomains.inside_isBounded.subset outside_inside)).elim
  · exact outside_outside

theorem originalCurve_diff_loop_subset_normalizedInverseArcPlaneLoopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Set.range r \ Set.range
        (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos radius_lt_two
          endpoints_eq) ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside := by
  let loopMap := data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
    radius_lt_two endpoints_eq
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  change Set.range r \ Set.range loopMap ⊆ loopDomains.outside
  intro point point_mem
  have point_originalOutsideClosure : point ∈ closure domains.outside := by
    apply frontier_subset_closure
    rw [domains.frontier_outside]
    exact point_mem.1
  have point_loopOutsideClosure : point ∈ closure loopDomains.outside :=
    closure_mono
      (data.originalOutside_subset_normalizedInverseArcPlaneLoopOutside center_norm radius_pos
        radius_lt_two energy_lt_top endpoints_eq)
      point_originalOutsideClosure
  rw [loopDomains.closure_outside_eq] at point_loopOutsideClosure
  exact point_loopOutsideClosure.resolve_right point_mem.2

end JordanInsideRiemannData

end Submission
