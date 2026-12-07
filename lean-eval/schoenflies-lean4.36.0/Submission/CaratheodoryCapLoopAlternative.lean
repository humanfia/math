import Submission.CaratheodoryCapLoopSaturation

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInversePlaneCap_subset_originalInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (radius : ℝ) :
    data.normalizedInversePlaneCap center radius ⊆ domains.inside := by
  rintro _ ⟨complexPoint, complexPoint_mem, rfl⟩
  have complexPoint_inside :=
    data.normalizedInverseCap_subset_complexInside center radius complexPoint_mem
  rw [complexJordanInside] at complexPoint_inside
  obtain ⟨planePoint, planePoint_inside, planePoint_eq⟩ := complexPoint_inside
  have inverse_eq : planeComplexHomeomorph.symm complexPoint = planePoint := by
    rw [← planePoint_eq]
    exact planeComplexHomeomorph.symm_apply_apply planePoint
  rw [inverse_eq]
  exact planePoint_inside

theorem normalizedInversePlaneCap_eq_loopInside_or_subset_loopOutside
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
    data.normalizedInversePlaneCap center radius = loopDomains.inside ∨
      data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside := by
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  change data.normalizedInversePlaneCap center radius = loopDomains.inside ∨
    data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside
  rcases data.normalizedInversePlaneCap_loopSide_dichotomy center_norm radius_pos radius_lt_two
      energy_lt_top endpoints_eq with cap_subset_inside | cap_subset_outside
  · exact Or.inl (data.normalizedInversePlaneCap_eq_loopInside_of_subset center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq cap_subset_inside)
  · exact Or.inr cap_subset_outside

theorem normalizedInversePlaneCap_eq_loopInside_of_not_subset_loopOutside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞)
    (endpoints_eq :
      data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two =
        data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos radius_lt_two)
    (not_subset_outside : ¬data.normalizedInversePlaneCap center radius ⊆
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).outside) :
    data.normalizedInversePlaneCap center radius =
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius radius_pos
        radius_lt_two energy_lt_top endpoints_eq).inside := by
  rcases data.normalizedInversePlaneCap_eq_loopInside_or_subset_loopOutside center_norm radius_pos
      radius_lt_two energy_lt_top endpoints_eq with cap_eq_inside | cap_subset_outside
  · exact cap_eq_inside
  · exact (not_subset_outside cap_subset_outside).elim

end JordanInsideRiemannData

end Submission
