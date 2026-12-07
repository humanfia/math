import Submission.CaratheodoryCollisionRemainderDiameter
import Submission.CaratheodoryCapLoopBranches

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem shrinkingAnnulus_mem_lt_one {n : ℕ} {radius : ℝ}
    (radius_mem : radius ∈ shrinkingAnnulus n) : radius < 1 := by
  have scale_le_half : shrinkingScale n ≤ 1 / 2 := by
    rw [shrinkingScale, pow_succ]
    calc
      (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ≤ 1 * (2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := by norm_num
  calc
    radius < 2 * shrinkingScale n := radius_mem.2
    _ ≤ 2 * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left scale_le_half (by norm_num)
    _ = 1 := by norm_num

namespace NormalizedInverseArcCollisionRouteData

theorem eventually_cap_eq_loopInside
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    (route : NormalizedInverseArcCollisionRouteData data center center_norm radii radii_pos
      radii_lt_two)
    (radii_mem : ∀ n, radii n ∈ shrinkingAnnulus n) :
    ∀ᶠ n in atTop,
      let radius := radii (n + route.offset)
      let loopDomains := data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm
        radius (radii_pos (n + route.offset)) (radii_lt_two (n + route.offset))
        (route.energy_lt_top n) (route.endpoints_eq n)
      data.normalizedInversePlaneCap center radius = loopDomains.inside ∧
        data.normalizedInversePlaneRemainder center radius ⊆ loopDomains.outside ∧
        (data.basePoint : Plane) ∈ loopDomains.outside := by
  have separation_pos := data.normalizedInversePlaneRemainderSeparation_pos center_norm
  have eventually_inside_small := route.inside_diam_tendsto.eventually_lt_const separation_pos
  filter_upwards [eventually_inside_small] with n inside_diam_lt
  dsimp only
  have radius_lt_one : radii (n + route.offset) < 1 :=
    shrinkingAnnulus_mem_lt_one (radii_mem (n + route.offset))
  rcases data.normalizedInversePlaneCap_remainder_loopInside_alternative center_norm
      (radii_pos (n + route.offset)) radius_lt_one (radii_lt_two (n + route.offset))
      (route.energy_lt_top n) (route.endpoints_eq n) with cap_branch | remainder_branch
  · exact cap_branch
  · exfalso
    have remainder_diam_lower :=
      data.normalizedInversePlaneRemainderSeparation_le_diam center_norm radius_lt_one
    rw [remainder_branch.1] at remainder_diam_lower
    exact (not_lt_of_ge remainder_diam_lower) inside_diam_lt

end NormalizedInverseArcCollisionRouteData

end

end JordanInsideRiemannData

end Submission
