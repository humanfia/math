import Submission.CaratheodoryCapLoopCurveDiameter

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInverseArcPlaneLoopMap_range_diam_tendsto_zero_of_scaled_energy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (energy_lt_top : ∀ n,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0))
    (endpoints_eq : ∀ n,
      data.normalizedInverseArcLeftEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n) =
        data.normalizedInverseArcRightEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n)) :
    Tendsto
      (fun n ↦ Metric.diam (Set.range
        (data.normalizedInverseArcPlaneLoopMap center center_norm (radii n) (radii_pos n)
          (radii_lt_two n) (endpoints_eq n)))) atTop (𝓝 0) := by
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
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.diam_nonneg) _ bound_tendsto
  exact Eventually.of_forall fun n ↦
    data.normalizedInverseArcPlaneLoopMap_range_diam_le center center_norm (radii n)
      (radii_pos n) (radii_lt_two n) (energy_lt_top n) (endpoints_eq n)

theorem normalizedInverseArcPlaneLoopInside_diam_tendsto_zero_of_scaled_energy
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (energy_lt_top : ∀ n,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0))
    (endpoints_eq : ∀ n,
      data.normalizedInverseArcLeftEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n) =
        data.normalizedInverseArcRightEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n)) :
    Tendsto
      (fun n ↦ Metric.diam
        (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm (radii n)
          (radii_pos n) (radii_lt_two n) (energy_lt_top n) (endpoints_eq n)).inside)
      atTop (𝓝 0) := by
  have sqrt_energy_tendsto : Tendsto
      (fun n ↦ Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal))
      atTop (𝓝 0) := by
    simpa using scaled_energy_tendsto.sqrt
  have bound_tendsto : Tendsto
      (fun n ↦ 2 * (Real.sqrt ((radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal) *
        Real.sqrt Real.pi)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (sqrt_energy_tendsto.mul_const (Real.sqrt Real.pi))
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.diam_nonneg) _ bound_tendsto
  exact Eventually.of_forall fun n ↦
    data.normalizedInverseArcPlaneLoopInside_diam_le center center_norm (radii n)
      (radii_pos n) (radii_lt_two n) (energy_lt_top n) (endpoints_eq n)

end

end JordanInsideRiemannData

end Submission
