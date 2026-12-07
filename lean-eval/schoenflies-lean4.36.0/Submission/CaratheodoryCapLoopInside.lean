import Submission.CaratheodoryCapLoopOrientation

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

theorem normalizedInverseArcPlaneLoopInside_subset_originalInside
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
    loopDomains.inside ⊆ domains.inside := by
  let loopMap := data.normalizedInverseArcPlaneLoopMap center center_norm radius radius_pos
    radius_lt_two endpoints_eq
  let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm radius
    radius_pos radius_lt_two energy_lt_top endpoints_eq
  change loopDomains.inside ⊆ domains.inside
  intro point point_loopInside
  have point_not_loop : point ∉ Set.range loopMap :=
    loopDomains.inside_subset_complement point_loopInside
  have point_not_originalOutside : point ∉ domains.outside := by
    intro point_originalOutside
    have point_loopOutside :=
      data.originalOutside_subset_normalizedInverseArcPlaneLoopOutside center_norm radius_pos
        radius_lt_two energy_lt_top endpoints_eq point_originalOutside
    exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_loopInside point_loopOutside
  have point_not_originalCurve : point ∉ Set.range r := by
    intro point_originalCurve
    have point_loopOutside :=
      data.originalCurve_diff_loop_subset_normalizedInverseArcPlaneLoopOutside center_norm radius_pos
        radius_lt_two energy_lt_top endpoints_eq ⟨point_originalCurve, point_not_loop⟩
    exact Set.disjoint_left.mp loopDomains.inside_outside_disjoint point_loopInside point_loopOutside
  have point_originalComplement : point ∈ (Set.range r)ᶜ := point_not_originalCurve
  rw [domains.complement_eq] at point_originalComplement
  exact point_originalComplement.resolve_right point_not_originalOutside

end JordanInsideRiemannData

end Submission
