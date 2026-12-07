import Submission.CaratheodoryCapLoopDiameterLimit

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem exists_normalizedInverseArcPlaneLoop_collision_tail_diam_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (energy_lt_top : ∀ᶠ n in atTop,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0))
    (endpoints_eq : ∀ᶠ n in atTop,
      data.normalizedInverseArcLeftEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n) =
        data.normalizedInverseArcRightEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n)) :
    ∃ (offset : ℕ)
      (tail_energy_lt_top : ∀ n,
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii (n + offset)) < ∞)
      (tail_endpoints_eq : ∀ n,
        data.normalizedInverseArcLeftEndpoint center center_norm (radii (n + offset))
            (radii_pos (n + offset)) (radii_lt_two (n + offset)) =
          data.normalizedInverseArcRightEndpoint center center_norm (radii (n + offset))
            (radii_pos (n + offset)) (radii_lt_two (n + offset))),
      Tendsto
          (fun n ↦ Metric.diam (Set.range
            (data.normalizedInverseArcPlaneLoopMap center center_norm (radii (n + offset))
              (radii_pos (n + offset)) (radii_lt_two (n + offset))
              (tail_endpoints_eq n)))) atTop (𝓝 0) ∧
        Tendsto
          (fun n ↦ Metric.diam
            (data.normalizedInverseArcPlaneLoopJordanDomainData center center_norm
              (radii (n + offset)) (radii_pos (n + offset)) (radii_lt_two (n + offset))
              (tail_energy_lt_top n) (tail_endpoints_eq n)).inside) atTop (𝓝 0) := by
  rcases eventually_atTop.mp (energy_lt_top.and endpoints_eq) with ⟨offset, offset_spec⟩
  let tailRadii : ℕ → ℝ := fun n ↦ radii (n + offset)
  have tailRadii_pos : ∀ n, 0 < tailRadii n := fun n ↦ radii_pos (n + offset)
  have tailRadii_lt_two : ∀ n, tailRadii n < 2 := fun n ↦ radii_lt_two (n + offset)
  have tail_energy_lt_top : ∀ n,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (tailRadii n) < ∞ := fun n ↦
    (offset_spec (n + offset) (Nat.le_add_left offset n)).1
  have tail_endpoints_eq : ∀ n,
      data.normalizedInverseArcLeftEndpoint center center_norm (tailRadii n) (tailRadii_pos n)
          (tailRadii_lt_two n) =
        data.normalizedInverseArcRightEndpoint center center_norm (tailRadii n) (tailRadii_pos n)
          (tailRadii_lt_two n) := fun n ↦
    (offset_spec (n + offset) (Nat.le_add_left offset n)).2
  have tail_scaled_energy_tendsto : Tendsto
      (fun n ↦ (tailRadii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (tailRadii n)).toReal)
      atTop (𝓝 0) := by
    simpa [tailRadii] using (tendsto_add_atTop_iff_nat offset).2 scaled_energy_tendsto
  refine ⟨offset, tail_energy_lt_top, tail_endpoints_eq, ?_, ?_⟩
  · exact data.normalizedInverseArcPlaneLoopMap_range_diam_tendsto_zero_of_scaled_energy
      center center_norm tailRadii_pos tailRadii_lt_two tail_energy_lt_top
      tail_scaled_energy_tendsto tail_endpoints_eq
  · exact data.normalizedInverseArcPlaneLoopInside_diam_tendsto_zero_of_scaled_energy
      center center_norm tailRadii_pos tailRadii_lt_two tail_energy_lt_top
      tail_scaled_energy_tendsto tail_endpoints_eq

end

end JordanInsideRiemannData

end Submission
