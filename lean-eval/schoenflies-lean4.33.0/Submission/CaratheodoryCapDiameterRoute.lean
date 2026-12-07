import Submission.CaratheodoryCollisionOrientation
import Submission.CaratheodorySelectedCrosscutSaturation

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

namespace NormalizedInverseArcCollisionRouteData

theorem normalizedInversePlaneCap_diam_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    (route : NormalizedInverseArcCollisionRouteData data center center_norm radii radii_pos
      radii_lt_two)
    (radii_mem : ∀ n, radii n ∈ shrinkingAnnulus n) :
    Tendsto (fun n ↦ Metric.diam
      (data.normalizedInversePlaneCap center (radii (n + route.offset)))) atTop (𝓝 0) := by
  apply route.inside_diam_tendsto.congr'
  filter_upwards [route.eventually_cap_eq_loopInside data center center_norm radii_mem] with n hn
  dsimp only at hn
  exact (congrArg Metric.diam hn.1).symm

end NormalizedInverseArcCollisionRouteData

namespace NormalizedInverseArcNoncollisionBoundaryTailData

theorem normalizedInversePlaneCap_diam_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    {route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two}
    (tail : NormalizedInverseArcNoncollisionBoundaryTailData data center center_norm radii_pos
      radii_lt_two route) :
    Tendsto (fun n ↦ Metric.diam (data.normalizedInversePlaneCap center
      (radii (route.indices (n + tail.offset))))) atTop (𝓝 0) := by
  apply tail.selectedCrosscutInside_diam_tendsto_zero.congr'
  filter_upwards [tail.eventually_normalizedInversePlaneCap_eq_selectedCrosscutInside] with n hn
  exact (congrArg Metric.diam hn.1).symm

end NormalizedInverseArcNoncollisionBoundaryTailData

structure NormalizedInversePlaneCapDiameterRouteData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) where
  radii : ℕ → ℝ
  radii_pos : ∀ n, 0 < radii n
  radii_lt_one : ∀ n, radii n < 1
  radii_tendsto : Tendsto radii atTop (𝓝 0)
  cap_diam_tendsto : Tendsto
    (fun n ↦ Metric.diam (data.normalizedInversePlaneCap center (radii n))) atTop (𝓝 0)

theorem exists_normalizedInversePlaneCapDiameterRouteData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    Nonempty (NormalizedInversePlaneCapDiameterRouteData data center) := by
  let selected := Classical.choice
    (data.exists_normalizedInverseArcSelectedRadiusRouteData center center_norm)
  rcases selected.route with collision | noncollision
  · let capRadii : ℕ → ℝ := fun n ↦ selected.radii (n + collision.offset)
    have selectedRadii_tendsto : Tendsto selected.radii atTop (𝓝 0) := by
      apply squeeze_zero
      · intro n
        exact (shrinkingAnnulus_subset_Ioi n (selected.radii_mem n)).le
      · intro n
        exact (selected.radii_mem n).2.le
      · simpa using shrinkingScale_tendsto_zero.const_mul 2
    exact ⟨{
      radii := capRadii
      radii_pos := fun n ↦ selected.radii_pos (n + collision.offset)
      radii_lt_one := fun n ↦ shrinkingAnnulus_mem_lt_one
        (selected.radii_mem (n + collision.offset))
      radii_tendsto := by
        simpa [capRadii] using
          (tendsto_add_atTop_iff_nat collision.offset).2 selectedRadii_tendsto
      cap_diam_tendsto := by
        simpa [capRadii] using collision.normalizedInversePlaneCap_diam_tendsto_zero
          data center center_norm selected.radii_mem }⟩
  · let tail := Classical.choice (noncollision.exists_boundaryTailData data center center_norm)
    let capRadii : ℕ → ℝ := fun n ↦ selected.radii
      (noncollision.indices (n + tail.offset))
    exact ⟨{
      radii := capRadii
      radii_pos := fun n ↦ selected.radii_pos _
      radii_lt_one := fun n ↦ shrinkingAnnulus_mem_lt_one (selected.radii_mem _)
      radii_tendsto := by
        simpa [capRadii] using
          (tendsto_add_atTop_iff_nat tail.offset).2 noncollision.radii_tendsto
      cap_diam_tendsto := by
        simpa [capRadii] using tail.normalizedInversePlaneCap_diam_tendsto_zero }⟩

end

end JordanInsideRiemannData

end Submission
