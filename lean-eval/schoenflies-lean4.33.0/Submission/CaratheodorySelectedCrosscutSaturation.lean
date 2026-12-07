import Submission.CaratheodoryCollisionRemainderDiameter
import Submission.CaratheodoryCrosscutSaturation
import Submission.CaratheodorySelectedCrosscutDiameter

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

namespace NormalizedInverseArcBoundaryParameters

theorem normalizedInversePlaneCap_remainder_selectedCrosscutInside_alternative
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radius : ℝ} {radius_pos : 0 < radius} (radius_lt_one : radius < 1)
    {radius_lt_two : radius < 2}
    (parameters : NormalizedInverseArcBoundaryParameters data center center_norm radius radius_pos
      radius_lt_two)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    let loopDomains := parameters.selectedCrosscutJordanDomainData energy_lt_top
    (data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.outside) ∨
      (data.normalizedInversePlaneRemainder center radius = loopDomains.inside ∧
        data.normalizedInversePlaneCap center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.inside) := by
  by_cases hshort : Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.left)
      (JordanCurveExt.Transport.sphereEquiv parameters.right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv parameters.right)
        (JordanCurveExt.Transport.sphereEquiv parameters.left)
  · rw [selectedCrosscutJordanDomainData, selectedBoundaryCrosscut, if_pos hshort]
    exact parameters.normalizedInversePlaneCap_remainder_leftCrosscutInside_alternative
      radius_lt_one energy_lt_top
  · rw [selectedCrosscutJordanDomainData, selectedBoundaryCrosscut, if_neg hshort]
    exact parameters.normalizedInversePlaneCap_remainder_rightCrosscutInside_alternative
      radius_lt_one energy_lt_top

end NormalizedInverseArcBoundaryParameters

namespace NormalizedInverseArcNoncollisionBoundaryTailData

theorem eventually_normalizedInversePlaneCap_eq_selectedCrosscutInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    {route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two}
    (tail : NormalizedInverseArcNoncollisionBoundaryTailData data center center_norm radii_pos
      radii_lt_two route) :
    ∀ᶠ n in atTop,
      data.normalizedInversePlaneCap center (radii (route.indices (n + tail.offset))) =
          ((tail.parameters n).selectedCrosscutJordanDomainData
            (tail.energy_lt_top n)).inside ∧
        data.normalizedInversePlaneRemainder center
            (radii (route.indices (n + tail.offset))) ⊆
          ((tail.parameters n).selectedCrosscutJordanDomainData
            (tail.energy_lt_top n)).outside ∧
        (data.basePoint : Plane) ∈
          ((tail.parameters n).selectedCrosscutJordanDomainData
            (tail.energy_lt_top n)).outside := by
  have selectedInside_diam_lt : ∀ᶠ n in atTop,
      Metric.diam ((tail.parameters n).selectedCrosscutJordanDomainData
        (tail.energy_lt_top n)).inside <
        data.normalizedInversePlaneRemainderSeparation center :=
    tail.selectedCrosscutInside_diam_tendsto_zero.eventually_lt_const
      (data.normalizedInversePlaneRemainderSeparation_pos center_norm)
  have tailRadii_tendsto : Tendsto
      (fun n ↦ radii (route.indices (n + tail.offset))) atTop (𝓝 0) := by
    simpa using (tendsto_add_atTop_iff_nat tail.offset).2 route.radii_tendsto
  have radius_lt_one : ∀ᶠ n in atTop,
      radii (route.indices (n + tail.offset)) < 1 :=
    tailRadii_tendsto.eventually_lt_const zero_lt_one
  filter_upwards [selectedInside_diam_lt, radius_lt_one] with n diam_lt radius_lt_one
  rcases (tail.parameters n).normalizedInversePlaneCap_remainder_selectedCrosscutInside_alternative
      radius_lt_one (tail.energy_lt_top n) with cap_inside | remainder_inside
  · exact cap_inside
  · have separation_le := data.normalizedInversePlaneRemainderSeparation_le_diam center_norm
      radius_lt_one
    rw [remainder_inside.1] at separation_le
    exact (not_lt_of_ge separation_le diam_lt).elim

end NormalizedInverseArcNoncollisionBoundaryTailData

end

end JordanInsideRiemannData

end Submission
