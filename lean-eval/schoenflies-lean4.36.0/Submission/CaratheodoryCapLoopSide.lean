import Submission.CaratheodoryArcLoopRange
import Submission.CaratheodoryCapFrontierCurve

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable def normalizedInversePlaneCap
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) : Set Plane :=
  planeComplexHomeomorph.symm '' data.normalizedInverseCap center radius

theorem normalizedInversePlaneCap_isOpen
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    IsOpen (data.normalizedInversePlaneCap center radius) :=
  planeComplexHomeomorph.symm.isOpen_image.mpr
    (data.normalizedInverseCap_isOpen center radius)

theorem normalizedInversePlaneCap_isConnected
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2) :
    IsConnected (data.normalizedInversePlaneCap center radius) := by
  rw [normalizedInversePlaneCap, planeComplexHomeomorph.symm.isConnected_image]
  exact data.normalizedInverseCap_isConnected center_norm radius_pos radius_lt_two

theorem normalizedInversePlaneCap_isBounded
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    Bornology.IsBounded (data.normalizedInversePlaneCap center radius) :=
  planeComplexLinearIsometry.symm.isometry.lipschitz.isBounded_image
    (data.normalizedInverseCap_isBounded center radius)

theorem normalizedInverseCap_disjoint_extension_range
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInverseCap center radius)
      (((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two)) := by
  apply Set.disjoint_left.mpr
  intro point point_mem_cap point_mem_extension
  obtain ⟨extensionPoint, ⟨angle, rfl⟩, rfl⟩ := point_mem_extension
  have point_mem_frontier :
      (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
        angle : ℂ) ∈ frontier (data.normalizedInverseCap center radius) :=
    data.normalizedInverseArcExtension_range_subset_inverseCap_frontier center_norm radius_pos
      radius_lt_two energy_lt_top ⟨angle, rfl⟩
  exact Set.disjoint_left.mp
    (disjoint_frontier_iff_isOpen.mpr
      (data.normalizedInverseCap_isOpen center radius)).symm
    point_mem_cap point_mem_frontier

theorem normalizedInversePlaneCap_disjoint_loop
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two) :
    Disjoint (data.normalizedInversePlaneCap center radius)
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq)) := by
  apply Set.disjoint_left.mpr
  intro point point_mem_cap point_mem_loop
  obtain ⟨complexPoint, complexPoint_mem_cap, rfl⟩ := point_mem_cap
  have complexPoint_mem_loop : complexPoint ∈
      ((↑) : closure (complexJordanInside domains) → ℂ) ''
        Set.range (data.normalizedInverseArcExtension center center_norm radius radius_pos
          radius_lt_two) := by
    rw [← data.normalizedInverseArcPlaneLoopMap_complex_range center center_norm radius radius_pos
      radius_lt_two endpoints_eq]
    exact ⟨planeComplexHomeomorph.symm complexPoint, point_mem_loop,
      planeComplexHomeomorph.apply_symm_apply complexPoint⟩
  exact Set.disjoint_left.mp
    (data.normalizedInverseCap_disjoint_extension_range center_norm radius_pos radius_lt_two
      energy_lt_top)
    complexPoint_mem_cap complexPoint_mem_loop

theorem normalizedInversePlaneCap_loopSide_dichotomy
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
    data.normalizedInversePlaneCap center radius ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  have cap_subset_complement : data.normalizedInversePlaneCap center radius ⊆
      (Set.range (data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
        radius_lt_two endpoints_eq))ᶜ := by
    intro point point_mem
    exact fun point_mem_loop ↦ Set.disjoint_left.mp
      (data.normalizedInversePlaneCap_disjoint_loop center_norm radius_pos radius_lt_two
        energy_lt_top endpoints_eq) point_mem point_mem_loop
  have cap_cover : data.normalizedInversePlaneCap center radius ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    exact cap_subset_complement
  exact IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
    loopDomains.inside_outside_disjoint cap_cover
    (data.normalizedInversePlaneCap_isConnected center_norm radius_pos radius_lt_two).isPreconnected

end JordanInsideRiemannData

end Submission
