import Submission.CaratheodoryCapLoopCollisionDichotomy

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

structure NormalizedInverseArcCollisionRouteData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radii : ℕ → ℝ) (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2) where
  offset : ℕ
  energy_lt_top : ∀ n,
    normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center (radii (n + offset)) < ∞
  endpoints_eq : ∀ n,
    data.normalizedInverseArcLeftEndpoint center center_norm (radii (n + offset))
        (radii_pos (n + offset)) (radii_lt_two (n + offset)) =
      data.normalizedInverseArcRightEndpoint center center_norm (radii (n + offset))
        (radii_pos (n + offset)) (radii_lt_two (n + offset))
  curve_diam_tendsto : Tendsto
    (fun n ↦ Metric.diam (Set.range
      (data.normalizedInverseArcPlaneLoopMap center center_norm (radii (n + offset))
        (radii_pos (n + offset)) (radii_lt_two (n + offset)) (endpoints_eq n))))
    atTop (𝓝 0)
  inside_diam_tendsto : Tendsto
    (fun n ↦ Metric.diam
      (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm
        (radii (n + offset)) (radii_pos (n + offset)) (radii_lt_two (n + offset))
        (energy_lt_top n) (endpoints_eq n)).inside)
    atTop (𝓝 0)

structure NormalizedInverseArcNoncollisionRouteData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    (radii : ℕ → ℝ) (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2) where
  indices : ℕ → ℕ
  indices_strictMono : StrictMono indices
  endpoints_ne : ∀ n,
    data.normalizedInverseArcLeftEndpoint center center_norm (radii (indices n))
        (radii_pos (indices n)) (radii_lt_two (indices n)) ≠
      data.normalizedInverseArcRightEndpoint center center_norm (radii (indices n))
        (radii_pos (indices n)) (radii_lt_two (indices n))
  radii_tendsto : Tendsto (fun n ↦ radii (indices n)) atTop (𝓝 0)
  energy_lt_top : ∀ᶠ n in atTop,
    normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center (radii (indices n)) < ∞
  scaled_energy_tendsto : Tendsto
    (fun n ↦ (radii (indices n)) ^ 2 *
      (normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii (indices n))).toReal)
    atTop (𝓝 0)

structure NormalizedInverseArcSelectedRadiusRouteData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) where
  radii : ℕ → ℝ
  radii_mem : ∀ n, radii n ∈ shrinkingAnnulus n
  radii_pos : ∀ n, 0 < radii n
  radii_lt_two : ∀ n, radii n < 2
  route :
    NormalizedInverseArcCollisionRouteData data center center_norm radii radii_pos radii_lt_two ⊕
      NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos radii_lt_two

theorem shrinkingAnnulus_mem_lt_two {n : ℕ} {radius : ℝ}
    (radius_mem : radius ∈ shrinkingAnnulus n) : radius < 2 := by
  calc
    radius < 2 * shrinkingScale n := radius_mem.2
    _ < 2 * 1 := mul_lt_mul_of_pos_left (by
      rw [shrinkingScale]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) (by norm_num)
    _ = 2 := by ring

theorem exists_normalizedInverseArcSelectedRadiusRouteData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1) :
    Nonempty (NormalizedInverseArcSelectedRadiusRouteData data center center_norm) := by
  obtain ⟨radii, radii_mem, radii_tendsto, energy_lt_top, scaled_energy_tendsto⟩ :=
    data.exists_normalized_shrinking_radii_real_angular_energy_tendsto_zero center_norm
  have radii_pos : ∀ n, 0 < radii n := fun n ↦
    shrinkingAnnulus_subset_Ioi n (radii_mem n)
  have radii_lt_two : ∀ n, radii n < 2 := fun n ↦
    shrinkingAnnulus_mem_lt_two (radii_mem n)
  rcases data.normalizedInverseArcEndpoint_collision_or_noncollision_subsequence center center_norm
      radii_pos radii_lt_two radii_tendsto energy_lt_top scaled_energy_tendsto with
    collision_eventually | noncollision
  · obtain ⟨offset, tail_energy_lt_top, tail_endpoints_eq, curve_diam_tendsto,
        inside_diam_tendsto⟩ :=
      data.exists_normalizedInverseArcPlaneLoop_collision_tail_diam_tendsto_zero center
        center_norm radii_pos radii_lt_two energy_lt_top scaled_energy_tendsto
        collision_eventually
    exact ⟨{
      radii := radii
      radii_mem := radii_mem
      radii_pos := radii_pos
      radii_lt_two := radii_lt_two
      route := Sum.inl {
        offset := offset
        energy_lt_top := tail_energy_lt_top
        endpoints_eq := tail_endpoints_eq
        curve_diam_tendsto := curve_diam_tendsto
        inside_diam_tendsto := inside_diam_tendsto } }⟩
  · obtain ⟨indices, indices_strictMono, endpoints_ne, subsequence_radii_tendsto,
        subsequence_energy_lt_top, subsequence_scaled_energy_tendsto⟩ := noncollision
    exact ⟨{
      radii := radii
      radii_mem := radii_mem
      radii_pos := radii_pos
      radii_lt_two := radii_lt_two
      route := Sum.inr {
        indices := indices
        indices_strictMono := indices_strictMono
        endpoints_ne := endpoints_ne
        radii_tendsto := subsequence_radii_tendsto
        energy_lt_top := subsequence_energy_lt_top
        scaled_energy_tendsto := subsequence_scaled_energy_tendsto } }⟩

end

end JordanInsideRiemannData

end Submission
