import Submission.CaratheodoryRemainderTransport

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInversePlaneRemainder_loopSide_dichotomy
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
    (data.normalizedInversePlaneRemainder_isConnected center_norm radius_pos
      radius_lt_one).isPreconnected

theorem normalizedInversePlaneRemainder_subset_loopOutside_of_basePoint_mem_loopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (basePoint_outside : (data.basePoint : Plane) ∈
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside) :
    data.normalizedInversePlaneRemainder center radius ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  rcases data.normalizedInversePlaneRemainder_loopSide_dichotomy center_norm radius_pos
      radius_lt_one radius_lt_two energy_lt_top endpoints_eq with
    remainder_inside | remainder_outside
  · exfalso
    exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint
      (remainder_inside (data.basePoint_mem_normalizedInversePlaneRemainder center_norm
        radius_lt_one)) basePoint_outside
  · exact remainder_outside

theorem normalizedInversePlaneRemainder_subset_loopInside_of_basePoint_mem_loopInside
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
    data.normalizedInversePlaneRemainder center radius ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  rcases data.normalizedInversePlaneRemainder_loopSide_dichotomy center_norm radius_pos
      radius_lt_one radius_lt_two energy_lt_top endpoints_eq with
    remainder_inside | remainder_outside
  · exact remainder_inside
  · exfalso
    exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint basePoint_inside
      (remainder_outside (data.basePoint_mem_normalizedInversePlaneRemainder center_norm
        radius_lt_one))

theorem basePoint_mem_loopInside_of_normalizedInversePlaneCap_subset_loopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (cap_subset_outside : data.normalizedInversePlaneCap center radius ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside) :
    (data.basePoint : Plane) ∈
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside := by
  let loopMap := data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
    radius_lt_two endpoints_eq
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  rcases data.basePoint_normalizedInverseArcPlaneLoopSide_dichotomy center_norm radius_pos
      radius_lt_one radius_lt_two energy_lt_top endpoints_eq with
    basePoint_inside | basePoint_outside
  · exact basePoint_inside
  · have remainder_subset_outside :=
      data.normalizedInversePlaneRemainder_subset_loopOutside_of_basePoint_mem_loopOutside
        center_norm radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq
        basePoint_outside
    obtain ⟨point, point_inside⟩ := loopDomains.inside_nonempty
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
      (remainder_subset_outside point_remainder)).elim

theorem normalizedInversePlaneRemainder_eq_loopInside_of_cap_subset_loopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_one : radius < 1)
    (radius_lt_two : radius < 2)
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
  have basePoint_inside :=
    data.basePoint_mem_loopInside_of_normalizedInversePlaneCap_subset_loopOutside center_norm
      radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq cap_subset_outside
  apply Set.Subset.antisymm
  · exact data.normalizedInversePlaneRemainder_subset_loopInside_of_basePoint_mem_loopInside
      center_norm radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq
      basePoint_inside
  · intro point point_inside
    rw [data.normalizedInversePlaneRemainder_eq_originalInside_diff_cap_union_loop center_norm
      radius_pos radius_lt_two energy_lt_top endpoints_eq]
    refine ⟨data.normalizedInverseArcPlaneLoopInside_subset_originalInside center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq point_inside, ?_⟩
    rintro (point_cap | point_loop)
    · exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_inside
        (cap_subset_outside point_cap)
    · exact loopDomains.inside_subset_complement point_inside point_loop

theorem normalizedInversePlaneCap_remainder_loopInside_alternative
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
    (data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.outside) ∨
      (data.normalizedInversePlaneRemainder center radius = loopDomains.inside ∧
        data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.inside) := by
  rcases data.normalizedInversePlaneCap_eq_loopInside_or_subset_loopOutside center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq with cap_eq_inside | cap_subset_outside
  · have basePoint_outside :=
      data.basePoint_mem_loopOutside_of_normalizedInversePlaneCap_eq_loopInside center_norm
        radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq cap_eq_inside
    exact Or.inl ⟨cap_eq_inside,
      data.normalizedInversePlaneRemainder_subset_loopOutside_of_basePoint_mem_loopOutside
        center_norm radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq
        basePoint_outside,
      basePoint_outside⟩
  · have basePoint_inside :=
      data.basePoint_mem_loopInside_of_normalizedInversePlaneCap_subset_loopOutside center_norm
        radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq cap_subset_outside
    exact Or.inr ⟨
      data.normalizedInversePlaneRemainder_eq_loopInside_of_cap_subset_loopOutside center_norm
        radius_pos radius_lt_one radius_lt_two energy_lt_top endpoints_eq cap_subset_outside,
      cap_subset_outside, basePoint_inside⟩

end JordanInsideRiemannData

end Submission
