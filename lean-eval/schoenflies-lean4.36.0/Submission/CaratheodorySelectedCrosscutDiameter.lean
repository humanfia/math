import Submission.CaratheodorySelectedCrosscut
import Submission.CaratheodoryCapLoopDiameter

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real unitInterval

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInverseArcPlanePath_range_diam_le
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1)
    {radius : ℝ} (radius_pos : 0 < radius) (radius_lt_two : radius < 2)
    (energy_lt_top : normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center radius < ∞) :
    Metric.diam (Set.range (data.normalizedInverseArcPlanePath center center_norm radius
      radius_pos radius_lt_two energy_lt_top)) ≤
      Real.sqrt (radius ^ 2 * (normalizedAngularCircleEnergy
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
  apply (Metric.diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)) fun first first_mem second second_mem ↦ ?_)
  obtain ⟨firstParameter, rfl⟩ := first_mem
  obtain ⟨secondParameter, rfl⟩ := second_mem
  calc
    dist
        (data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
          energy_lt_top firstParameter)
        (data.normalizedInverseArcPlanePath center center_norm radius radius_pos radius_lt_two
          energy_lt_top secondParameter) =
        dist (extension (normalizedArcClosurePath radius radius_lt_two firstParameter))
          (extension (normalizedArcClosurePath radius radius_lt_two secondParameter)) := by
      exact planeComplexLinearIsometry.symm.isometry.dist_eq _ _
    _ ≤ Metric.diam (Set.range extension) := Metric.dist_le_diam_of_mem extension_bounded
      ⟨_, rfl⟩ ⟨_, rfl⟩
    _ ≤ _ := by
      simpa only [extension] using
        data.diam_normalizedInverseArcExtension_complex_range_le center_norm radius_pos
          radius_lt_two energy_lt_top

theorem normalizedInverseArcPlanePath_range_diam_tendsto_zero_of_scaled_energy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (energy_lt_top : ∀ n, normalizedAngularCircleEnergy
      (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto (fun n ↦ (radii n) ^ 2 *
      (normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.diam (Set.range
      (data.normalizedInverseArcPlanePath center center_norm (radii n) (radii_pos n)
        (radii_lt_two n) (energy_lt_top n)))) atTop (𝓝 0) := by
  have bound_tendsto : Tendsto (fun n ↦ Real.sqrt ((radii n) ^ 2 *
      (normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal) *
      Real.sqrt Real.pi) atTop (𝓝 0) := by
    simpa using scaled_energy_tendsto.sqrt.mul_const (Real.sqrt Real.pi)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.diam_nonneg)
    (Eventually.of_forall fun n ↦ data.normalizedInverseArcPlanePath_range_diam_le center_norm
      (radii_pos n) (radii_lt_two n) (energy_lt_top n)) bound_tendsto

namespace NormalizedInverseArcNoncollisionBoundaryTailData

theorem selectedCrosscut_range_diam_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    {route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two}
    (tail : NormalizedInverseArcNoncollisionBoundaryTailData data center center_norm radii_pos
      radii_lt_two route) :
    Tendsto (fun n ↦ Metric.diam (Set.range
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).sphereMap))
      atTop (𝓝 0) := by
  let tailRadii : ℕ → ℝ := fun n ↦ radii (route.indices (n + tail.offset))
  have scaled_tendsto : Tendsto (fun n ↦ (tailRadii n) ^ 2 *
      (normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (tailRadii n)).toReal)
      atTop (𝓝 0) := by
    simpa [tailRadii] using
      (tendsto_add_atTop_iff_nat tail.offset).2 route.scaled_energy_tendsto
  have crosscut_tendsto :=
    data.normalizedInverseArcPlanePath_range_diam_tendsto_zero_of_scaled_energy center center_norm
      (fun n ↦ radii_pos _) (fun n ↦ radii_lt_two _) tail.energy_lt_top scaled_tendsto
  have boundary_tendsto : Tendsto (fun n ↦ Metric.diam (Set.range
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).boundary))
      atTop (𝓝 0) := by
    simpa only [(tail.parameters _).range_selectedBoundaryCrosscut_boundary] using
      tail.minorBoundary_diam_tendsto
  have selectedCrosscut_crosscut (n : ℕ) :
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).crosscut =
        data.normalizedInverseArcPlanePath center center_norm (tailRadii n)
          (radii_pos _) (radii_lt_two _) (tail.energy_lt_top n) := by
    by_cases hshort : Circle.angleDiff
        (JordanCurveExt.Transport.sphereEquiv (tail.parameters n).left)
        (JordanCurveExt.Transport.sphereEquiv (tail.parameters n).right) ≤
      Circle.angleDiff (JordanCurveExt.Transport.sphereEquiv (tail.parameters n).right)
        (JordanCurveExt.Transport.sphereEquiv (tail.parameters n).left)
    · rw [NormalizedInverseArcBoundaryParameters.selectedBoundaryCrosscut, if_pos hshort]
      rfl
    · rw [NormalizedInverseArcBoundaryParameters.selectedBoundaryCrosscut, if_neg hshort]
      rfl
  have selectedCrosscut_tendsto : Tendsto (fun n ↦ Metric.diam (Set.range
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).crosscut))
      atTop (𝓝 0) := by
    simpa only [selectedCrosscut_crosscut] using crosscut_tendsto
  have sum_tendsto : Tendsto (fun n ↦ Metric.diam (Set.range
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).crosscut) +
      Metric.diam (Set.range
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).boundary))
      atTop (𝓝 0) := by
    simpa using selectedCrosscut_tendsto.add boundary_tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.diam_nonneg) _ sum_tendsto
  exact Eventually.of_forall fun n ↦ by
    let pair := (tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)
    rw [pair.range_sphereMap, pair.range_loopPath]
    apply Metric.diam_union'
    rw [pair.ranges_inter]
    exact ⟨_, Set.mem_insert _ _⟩

theorem selectedCrosscutInside_diam_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    {data : JordanInsideRiemannData domains} {center : ℂ} {center_norm : ‖center‖ = 1}
    {radii : ℕ → ℝ} {radii_pos : ∀ n, 0 < radii n}
    {radii_lt_two : ∀ n, radii n < 2}
    {route : NormalizedInverseArcNoncollisionRouteData data center center_norm radii radii_pos
      radii_lt_two}
    (tail : NormalizedInverseArcNoncollisionBoundaryTailData data center center_norm radii_pos
      radii_lt_two route) :
    Tendsto (fun n ↦ Metric.diam
      ((tail.parameters n).selectedCrosscutJordanDomainData (tail.energy_lt_top n)).inside)
      atTop (𝓝 0) := by
  have bound_tendsto : Tendsto (fun n ↦ 2 * Metric.diam (Set.range
      ((tail.parameters n).selectedBoundaryCrosscut (tail.energy_lt_top n)).sphereMap))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul tail.selectedCrosscut_range_diam_tendsto_zero
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.diam_nonneg)
    (Eventually.of_forall fun n ↦
      ((tail.parameters n).selectedCrosscutJordanDomainData
        (tail.energy_lt_top n)).diam_inside_le_two_mul_diam_curve) bound_tendsto

end NormalizedInverseArcNoncollisionBoundaryTailData

end

end JordanInsideRiemannData

end Submission
