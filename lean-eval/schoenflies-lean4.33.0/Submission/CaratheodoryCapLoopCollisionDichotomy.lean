import Submission.CaratheodoryCapLoopCollisionTail

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

namespace JordanInsideRiemannData

noncomputable section

theorem normalizedInverseArcEndpoint_collision_or_noncollision_subsequence
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) (center_norm : ‖center‖ = 1)
    {radii : ℕ → ℝ} (radii_pos : ∀ n, 0 < radii n)
    (radii_lt_two : ∀ n, radii n < 2)
    (radii_tendsto : Tendsto radii atTop (𝓝 0))
    (energy_lt_top : ∀ᶠ n in atTop,
      normalizedAngularCircleEnergy
        (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞)
    (scaled_energy_tendsto : Tendsto
      (fun n ↦ (radii n) ^ 2 *
        (normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
      atTop (𝓝 0)) :
    (∀ᶠ n in atTop,
      data.normalizedInverseArcLeftEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n) =
        data.normalizedInverseArcRightEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n)) ∨
      ∃ indices : ℕ → ℕ,
        StrictMono indices ∧
        (∀ n,
          data.normalizedInverseArcLeftEndpoint center center_norm (radii (indices n))
              (radii_pos (indices n)) (radii_lt_two (indices n)) ≠
            data.normalizedInverseArcRightEndpoint center center_norm (radii (indices n))
              (radii_pos (indices n)) (radii_lt_two (indices n))) ∧
        Tendsto (fun n ↦ radii (indices n)) atTop (𝓝 0) ∧
        (∀ᶠ n in atTop,
          normalizedAngularCircleEnergy
            (diskDerivEnergyDensity data.complexInverseMap) center (radii (indices n)) < ∞) ∧
        Tendsto
          (fun n ↦ (radii (indices n)) ^ 2 *
            (normalizedAngularCircleEnergy
              (diskDerivEnergyDensity data.complexInverseMap) center
                (radii (indices n))).toReal)
          atTop (𝓝 0) := by
  by_cases collision_eventually : ∀ᶠ n in atTop,
      data.normalizedInverseArcLeftEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n) =
        data.normalizedInverseArcRightEndpoint center center_norm (radii n) (radii_pos n)
          (radii_lt_two n)
  · exact Or.inl collision_eventually
  · have noncollision_frequently : ∃ᶠ n in atTop,
        data.normalizedInverseArcLeftEndpoint center center_norm (radii n) (radii_pos n)
            (radii_lt_two n) ≠
          data.normalizedInverseArcRightEndpoint center center_norm (radii n) (radii_pos n)
            (radii_lt_two n) :=
      not_eventually.mp collision_eventually
    obtain ⟨indices, indices_strictMono, indices_noncollision⟩ :=
      extraction_of_frequently_atTop noncollision_frequently
    refine Or.inr ⟨indices, indices_strictMono, indices_noncollision, ?_, ?_, ?_⟩
    · exact radii_tendsto.comp indices_strictMono.tendsto_atTop
    · exact indices_strictMono.tendsto_atTop energy_lt_top
    · exact scaled_energy_tendsto.comp indices_strictMono.tendsto_atTop

end

end JordanInsideRiemannData

end Submission
