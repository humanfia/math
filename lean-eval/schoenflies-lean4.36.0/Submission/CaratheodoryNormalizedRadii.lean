import Submission.CaratheodoryOrientedEnergy

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

theorem continuous_diskCircleArc (center : ℂ) (radius : ℝ) :
    Continuous (diskCircleArc center radius) := by
  change Continuous (fun angle : ℝ => center * (1 - circleMap 0 radius angle))
  let leftMul : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) center
  change Continuous (leftMul ∘ fun angle : ℝ => 1 - circleMap 0 radius angle)
  exact leftMul.continuous.comp (continuous_const.sub (continuous_circleMap 0 radius))

noncomputable def normalizedAngularCircleEnergy (f : ℂ → ℝ≥0∞) (center : ℂ)
    (radius : ℝ) : ℝ≥0∞ :=
  ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi, f (diskCircleArc center radius angle)

theorem normalizedWeightedCircleEnergy_eq (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (center : ℂ) (radius : ℝ) :
    normalizedWeightedCircleEnergy f center radius =
      ENNReal.ofReal radius * normalizedAngularCircleEnergy f center radius := by
  change (∫⁻ angle, ENNReal.ofReal radius * f (diskCircleArc center radius angle) ∂
    volume.restrict (Set.Ioo (-Real.pi) Real.pi)) = _
  rw [lintegral_const_mul'' (ENNReal.ofReal radius)]
  · rfl
  exact (hf.comp (continuous_diskCircleArc center radius).measurable).aemeasurable.restrict

theorem normalizedWeightedCircleEnergy_eq_rotated (f : ℂ → ℝ≥0∞)
    (center : ℂ) (radius : ℝ) :
    normalizedWeightedCircleEnergy f center radius =
      weightedCircleEnergy (fun z => f (center + (-center) * z)) 0 radius := by
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro angle _
  change ENNReal.ofReal radius * f (diskCircleArc center radius angle) =
    ENNReal.ofReal radius * f (center + (-center) *
      (0 + Complex.polarCoord.symm (radius, angle)))
  rw [diskCircleArc_eq_center_add_rotated_polar]
  simp

theorem normalizedWeightedCircleEnergy_aemeasurable (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) (center : ℂ) :
    AEMeasurable (normalizedWeightedCircleEnergy f center)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let rotated : ℂ → ℝ≥0∞ := fun z => f (center + (-center) * z)
  have rotated_measurable : Measurable rotated :=
    hf.comp (measurable_const.add (measurable_const.mul measurable_id))
  apply (weightedCircleEnergy_aemeasurable rotated rotated_measurable 0).congr
  exact ae_of_all _ fun radius =>
    (normalizedWeightedCircleEnergy_eq_rotated f center radius).symm

theorem normalizedAngularCircleEnergy_lt_top_of_scaled_lt_top
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) (center : ℂ)
    {radius : ℝ} (radius_pos : 0 < radius)
    (hscaled : ENNReal.ofReal radius * normalizedWeightedCircleEnergy f center radius < ∞) :
    normalizedAngularCircleEnergy f center radius < ∞ := by
  have radius_ne_zero : ENNReal.ofReal radius ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr radius_pos)
  have weighted_lt_top : normalizedWeightedCircleEnergy f center radius < ∞ := by
    rcases ENNReal.mul_lt_top_iff.mp hscaled with h | h | h
    · exact h.2
    · exact False.elim (radius_ne_zero h)
    · rw [h]
      exact ENNReal.zero_lt_top
  rw [normalizedWeightedCircleEnergy_eq f hf center radius] at weighted_lt_top
  rcases ENNReal.mul_lt_top_iff.mp weighted_lt_top with h | h | h
  · exact h.2
  · exact False.elim (radius_ne_zero h)
  · rw [h]
    exact ENNReal.zero_lt_top

theorem scaledNormalizedWeightedCircleEnergy_toReal (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) (center : ℂ) {radius : ℝ} (radius_nonneg : 0 ≤ radius) :
    (ENNReal.ofReal radius * normalizedWeightedCircleEnergy f center radius).toReal =
      radius ^ 2 * (normalizedAngularCircleEnergy f center radius).toReal := by
  rw [normalizedWeightedCircleEnergy_eq f hf center radius]
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal radius_nonneg]
  ring

namespace JordanInsideRiemannData

theorem exists_normalized_shrinking_radii_real_angular_energy_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) {center : ℂ} (center_norm : ‖center‖ = 1) :
    ∃ radii : ℕ → ℝ,
      (∀ n, radii n ∈ shrinkingAnnulus n) ∧
      Tendsto radii atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        normalizedAngularCircleEnergy
          (diskDerivEnergyDensity data.complexInverseMap) center (radii n) < ∞) ∧
      Tendsto
        (fun n ↦ (radii n) ^ 2 *
          (normalizedAngularCircleEnergy
            (diskDerivEnergyDensity data.complexInverseMap) center (radii n)).toReal)
        atTop (𝓝 0) := by
  let density := diskDerivEnergyDensity data.complexInverseMap
  have density_measurable : Measurable density :=
    diskDerivEnergyDensity_measurable data.complexInverseMap
  obtain ⟨radii, radii_mem, radii_tendsto, scaled_energy_tendsto⟩ :=
    Submission.exists_shrinking_radii_scaled_energy_tendsto_zero
      (normalizedWeightedCircleEnergy density center)
      (normalizedWeightedCircleEnergy_aemeasurable density density_measurable center)
      (data.lintegral_normalizedWeightedCircleEnergy_lt_top center_norm)
  refine ⟨radii, radii_mem, radii_tendsto, ?_, ?_⟩
  · filter_upwards [scaled_energy_tendsto.eventually_lt_const ENNReal.zero_lt_top] with n hn
    apply normalizedAngularCircleEnergy_lt_top_of_scaled_lt_top density
      density_measurable center _ hn
    exact shrinkingAnnulus_subset_Ioi n (radii_mem n)
  · have toReal_tendsto :
        Tendsto
          (ENNReal.toReal ∘ fun n ↦ ENNReal.ofReal (radii n) *
            normalizedWeightedCircleEnergy density center (radii n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal (by simp)).comp scaled_energy_tendsto
    convert toReal_tendsto using 1
    ext n
    rw [Function.comp_apply]
    rw [scaledNormalizedWeightedCircleEnergy_toReal density density_measurable center]
    exact (shrinkingAnnulus_subset_Ioi n (radii_mem n)).le

end JordanInsideRiemannData

end Submission
