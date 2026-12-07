import Submission.CaratheodoryMinorBoundaryArc

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

theorem tendsto_dist_comp_zero_of_uniformContinuous
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {left right : ℕ → α} {f : α → β} (f_uniform : UniformContinuous f)
    (dist_tendsto : Tendsto (fun n ↦ dist (left n) (right n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (f (left n)) (f (right n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at dist_tendsto ⊢
  intro epsilon epsilon_pos
  obtain ⟨delta, delta_pos, image_dist_lt⟩ :=
    Metric.uniformContinuous_iff.mp f_uniform epsilon epsilon_pos
  obtain ⟨index, source_dist_lt⟩ := dist_tendsto delta delta_pos
  refine ⟨index, fun n index_le ↦ ?_⟩
  have source_lt : dist (left n) (right n) < delta := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using
      source_dist_lt n index_le
  have image_lt := image_dist_lt source_lt
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using image_lt

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInverseArcPlaneEndpoints_dist_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    dist
        (data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two)
        (data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two) ≤
      Real.sqrt (radius ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center radius).toReal) *
        Real.sqrt Real.pi := by
  let extension : closure (normalizedArcAngleSet radius) → ℂ := fun angle ↦
    (data.normalizedInverseArcExtension center center_norm radius radius_pos radius_lt_two
      angle : ℂ)
  letI : CompactSpace (closure (normalizedArcAngleSet radius)) :=
    isCompact_iff_compactSpace.mp (by
      rw [closure_normalizedArcAngleSet radius_lt_two]
      exact isCompact_Icc)
  have extension_bounded : Bornology.IsBounded (Set.range extension) :=
    (isCompact_range (continuous_subtype_val.comp
      (data.normalizedInverseArcExtension_continuous center_norm radius_pos radius_lt_two
        energy_lt_top))).isBounded
  have endpoint_dist_le : dist
      (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos radius_lt_two : ℂ)
      (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos
        radius_lt_two : ℂ) ≤ Metric.diam (Set.range extension) := by
    apply Metric.dist_le_diam_of_mem extension_bounded
    · exact ⟨normalizedArcLeftEndpointAngle radius radius_lt_two, rfl⟩
    · exact ⟨normalizedArcRightEndpointAngle radius radius_lt_two, rfl⟩
  calc
    dist
        (data.normalizedInverseArcLeftPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two)
        (data.normalizedInverseArcRightPlaneEndpoint center center_norm radius radius_pos
          radius_lt_two) =
        dist
          (data.normalizedInverseArcLeftEndpoint center center_norm radius radius_pos
            radius_lt_two : ℂ)
          (data.normalizedInverseArcRightEndpoint center center_norm radius radius_pos
            radius_lt_two : ℂ) := by
      exact planeComplexLinearIsometry.symm.isometry.dist_eq _ _
    _ ≤ Metric.diam (Set.range extension) := endpoint_dist_le
    _ ≤ _ := by
      simpa only [extension] using
        data.diam_normalizedInverseArcExtension_complex_range_le center_norm radius_pos
          radius_lt_two energy_lt_top

theorem normalizedInverseArcPlaneEndpoints_dist_tendsto_zero_of_scaled_energy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (energy_lt_top : ∀ n, normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist
      (data.normalizedInverseArcLeftPlaneEndpoint center center_norm (radii n) (radii_pos n)
        (radii_lt_two n))
      (data.normalizedInverseArcRightPlaneEndpoint center center_norm (radii n) (radii_pos n)
        (radii_lt_two n))) atTop (𝓝 0) := by
  have sqrt_energy_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal))
      atTop (𝓝 0) := by
    simpa using scaled_energy_tendsto.sqrt
  have bound_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal) *
        Real.sqrt Real.pi) atTop (𝓝 0) := by
    simpa using sqrt_energy_tendsto.mul_const (Real.sqrt Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (Eventually.of_forall fun n ↦ data.normalizedInverseArcPlaneEndpoints_dist_le center_norm
      (radii_pos n) (radii_lt_two n) (energy_lt_top n)) bound_tendsto

structure NormalizedInverseArcNoncollisionBoundaryTailData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two) where
  offset : ℕ
  energy_lt_top : ∀ n, normalizedAngularCircleEnergy
    (diskDerivEnergyDensity data.complexInverseMap) center (radii (route.indices (n + offset))) < ∞
  parameters : ∀ n, NormalizedInverseArcBoundaryParameters data center center_norm
    (radii (route.indices (n + offset))) (radii_pos (route.indices (n + offset)))
      (radii_lt_two (route.indices (n + offset)))
  planeEndpoint_dist_tendsto : Tendsto (fun n ↦ dist
    (data.normalizedInverseArcLeftPlaneEndpoint center center_norm
      (radii (route.indices (n + offset))) (radii_pos (route.indices (n + offset)))
      (radii_lt_two (route.indices (n + offset))))
    (data.normalizedInverseArcRightPlaneEndpoint center center_norm
      (radii (route.indices (n + offset))) (radii_pos (route.indices (n + offset)))
      (radii_lt_two (route.indices (n + offset))))) atTop (𝓝 0)
  parameter_dist_tendsto : Tendsto
    (fun n ↦ dist (parameters n).left (parameters n).right) atTop (𝓝 0)
  minorBoundary_diam_tendsto : Tendsto
    (fun n ↦ Metric.diam (Set.range
      (domains.minorCurveBoundaryPath (parameters n).left (parameters n).right))) atTop (𝓝 0)

namespace NormalizedInverseArcNoncollisionRouteData

theorem exists_boundaryTailData
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    (route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two) :
    Nonempty (NormalizedInverseArcNoncollisionBoundaryTailData data center center_norm radii_pos
      radii_lt_two route) := by
  rcases eventually_atTop.mp route.energy_lt_top with ⟨offset, offset_spec⟩
  let tailRadii : ℕ → ℝ := fun n ↦ radii (route.indices (n + offset))
  have tailRadii_pos : ∀ n, 0 < tailRadii n := fun n ↦ radii_pos _
  have tailRadii_lt_two : ∀ n, tailRadii n < 2 := fun n ↦ radii_lt_two _
  have tail_energy_lt_top : ∀ n, normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center (tailRadii n) < ∞ := fun n ↦
    offset_spec (n + offset) (Nat.le_add_left offset n)
  have tail_scaled_energy_tendsto : Tendsto
      (fun n ↦ (tailRadii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (tailRadii n)).toReal)
      atTop (𝓝 0) := by
    simpa [tailRadii] using
      (tendsto_add_atTop_iff_nat offset).2 route.scaled_energy_tendsto
  let parameters : ∀ n, NormalizedInverseArcBoundaryParameters data center center_norm
      (tailRadii n) (tailRadii_pos n) (tailRadii_lt_two n) := fun n ↦
    data.normalizedInverseArcBoundaryParameters center center_norm (tailRadii n)
      (tailRadii_pos n) (tailRadii_lt_two n) (tail_energy_lt_top n)
      (route.endpoints_ne (n + offset))
  have planeEndpoint_dist_tendsto :=
    data.normalizedInverseArcPlaneEndpoints_dist_tendsto_zero_of_scaled_energy center center_norm
      tailRadii_pos tailRadii_lt_two tail_energy_lt_top tail_scaled_energy_tendsto
  have curveParameter_dist_tendsto : Tendsto
      (fun n ↦ dist (parameters n).left (parameters n).right) atTop (𝓝 0) := by
    letI : CompactSpace (Set.range r) :=
      isCompact_iff_compactSpace.mp domains.curve_isCompact
    have curvePoint_dist_tendsto : Tendsto
        (fun n ↦ dist (domains.curveHomeomorph (parameters n).left)
          (domains.curveHomeomorph (parameters n).right)) atTop (𝓝 0) := by
      simpa only [Subtype.dist_eq, domains.coe_curveHomeomorph_apply,
        (parameters _).left_eval, (parameters _).right_eval] using planeEndpoint_dist_tendsto
    simpa only [domains.curveHomeomorph.symm_apply_apply] using
      tendsto_dist_comp_zero_of_uniformContinuous
        (CompactSpace.uniformContinuous_of_continuous domains.curveHomeomorph.symm.continuous)
        curvePoint_dist_tendsto
  have minorBoundary_diam_tendsto :=
    domains.diam_range_minorCurveBoundaryPath_tendsto_zero
      (fun n ↦ (parameters n).left) (fun n ↦ (parameters n).right)
      curveParameter_dist_tendsto
  exact ⟨{
    offset := offset
    energy_lt_top := tail_energy_lt_top
    parameters := parameters
    planeEndpoint_dist_tendsto := planeEndpoint_dist_tendsto
    parameter_dist_tendsto := curveParameter_dist_tendsto
    minorBoundary_diam_tendsto := minorBoundary_diam_tendsto }⟩

end NormalizedInverseArcNoncollisionRouteData

end

end JordanInsideRiemannData

end Submission
