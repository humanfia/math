import Submission.CaratheodoryCapLoopAlternative
import Submission.CaratheodoryCrosscutLoops

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInversePlaneCap_disjoint_inverseArcPlanePath
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInversePlaneCap center radius)
      (Set.range (data.normalizedInverseArcPlanePath center center_norm radius radius_pos
        radius_lt_two energy_lt_top)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨complexPoint, complexPoint_mem_cap, rfl⟩ ⟨parameter, path_eq⟩
  apply Set.disjoint_left.mp
    (data.normalizedInverseCap_disjoint_extension_range center_norm radius_pos radius_lt_two
      energy_lt_top) complexPoint_mem_cap
  let extensionPoint := data.normalizedInverseArcExtension center center_norm radius radius_pos
    radius_lt_two (normalizedArcClosurePath radius radius_lt_two parameter)
  refine ⟨extensionPoint, ⟨normalizedArcClosurePath radius radius_lt_two parameter, rfl⟩, ?_⟩
  apply planeComplexHomeomorph.symm.injective
  exact (data.normalizedInverseArcPlanePath_apply center center_norm radius radius_pos radius_lt_two
    energy_lt_top parameter).symm.trans path_eq

theorem normalizedInversePlaneCap_disjoint_boundary_of_range_subset_curve
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ)
    {boundary : Set Plane} (boundary_subset_curve : boundary ⊆ Set.range r) :
    Disjoint (data.normalizedInversePlaneCap center radius) boundary :=
  domains.curve_disjoint_inside.symm.mono
    (data.normalizedInversePlaneCap_subset_originalInside center radius) boundary_subset_curve

theorem normalizedInversePlaneCap_jordanSide_dichotomy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    {loopMap : UnitSphere → Plane} (loopDomains : JordanDomainData loopMap)
    (cap_disjoint_loop :
      Disjoint (data.normalizedInversePlaneCap center radius) (Set.range loopMap)) :
    data.normalizedInversePlaneCap center radius ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside := by
  have cap_subset_complement : data.normalizedInversePlaneCap center radius ⊆
      (Set.range loopMap)ᶜ := by
    intro point point_mem_cap point_mem_loop
    exact Set.disjoint_left.mp cap_disjoint_loop point_mem_cap point_mem_loop
  have cap_cover : data.normalizedInversePlaneCap center radius ⊆
      loopDomains.inside ∪ loopDomains.outside := by
    rw [← loopDomains.complement_eq]
    exact cap_subset_complement
  exact IsPreconnected.subset_or_subset loopDomains.inside_isOpen loopDomains.outside_isOpen
    loopDomains.inside_outside_disjoint cap_cover
    (data.normalizedInversePlaneCap_isConnected center_norm radius_pos radius_lt_two).isPreconnected

namespace NormalizedInverseArcBoundaryParameters

theorem normalizedInversePlaneCap_disjoint_rightCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInversePlaneCap center radius)
      (Set.range (parameters.rightBoundaryCrosscut energy_lt_top).sphereMap) := by
  rw [(parameters.rightBoundaryCrosscut energy_lt_top).range_sphereMap,
    (parameters.rightBoundaryCrosscut energy_lt_top).range_loopPath]
  apply Disjoint.union_right
  · exact data.normalizedInversePlaneCap_disjoint_inverseArcPlanePath center_norm radius_pos
      radius_lt_two energy_lt_top
  · exact data.normalizedInversePlaneCap_disjoint_boundary_of_range_subset_curve center radius
      parameters.rightToLeftBoundaryPath_range_subset_curve

theorem normalizedInversePlaneCap_disjoint_leftCrosscut
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Disjoint (data.normalizedInversePlaneCap center radius)
      (Set.range (parameters.leftBoundaryCrosscut energy_lt_top).sphereMap) := by
  rw [(parameters.leftBoundaryCrosscut energy_lt_top).range_sphereMap,
    (parameters.leftBoundaryCrosscut energy_lt_top).range_loopPath]
  apply Disjoint.union_right
  · exact data.normalizedInversePlaneCap_disjoint_inverseArcPlanePath center_norm radius_pos
      radius_lt_two energy_lt_top
  · exact data.normalizedInversePlaneCap_disjoint_boundary_of_range_subset_curve center radius
      parameters.leftToRightBoundaryPath_symm_range_subset_curve

theorem normalizedInversePlaneCap_rightCrosscutSide_dichotomy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    let loopDomains := parameters.rightCrosscutJordanDomainData energy_lt_top
    data.normalizedInversePlaneCap center radius ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside := by
  apply data.normalizedInversePlaneCap_jordanSide_dichotomy center_norm radius_pos radius_lt_two
  exact parameters.normalizedInversePlaneCap_disjoint_rightCrosscut energy_lt_top

theorem normalizedInversePlaneCap_leftCrosscutSide_dichotomy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    let loopDomains := parameters.leftCrosscutJordanDomainData energy_lt_top
    data.normalizedInversePlaneCap center radius ⊆ loopDomains.inside ∨
      data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside := by
  apply data.normalizedInversePlaneCap_jordanSide_dichotomy center_norm radius_pos radius_lt_two
  exact parameters.normalizedInversePlaneCap_disjoint_leftCrosscut energy_lt_top

theorem normalizedInversePlaneCap_crosscutSide_dichotomies
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    (data.normalizedInversePlaneCap center radius ⊆
          (parameters.rightCrosscutJordanDomainData energy_lt_top).inside ∨
        data.normalizedInversePlaneCap center radius ⊆
          (parameters.rightCrosscutJordanDomainData energy_lt_top).outside) ∧
      (data.normalizedInversePlaneCap center radius ⊆
          (parameters.leftCrosscutJordanDomainData energy_lt_top).inside ∨
        data.normalizedInversePlaneCap center radius ⊆
          (parameters.leftCrosscutJordanDomainData energy_lt_top).outside) :=
  ⟨parameters.normalizedInversePlaneCap_rightCrosscutSide_dichotomy energy_lt_top,
    parameters.normalizedInversePlaneCap_leftCrosscutSide_dichotomy energy_lt_top⟩

end NormalizedInverseArcBoundaryParameters

end

end JordanInsideRiemannData

end Submission
