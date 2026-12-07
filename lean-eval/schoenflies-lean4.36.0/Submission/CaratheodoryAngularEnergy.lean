import Submission.CaratheodoryRadii

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def angularCircleEnergy (f : ℂ → ℝ≥0∞) (center : ℂ)
    (radius : ℝ) : ℝ≥0∞ :=
  ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi, f (circleMap center radius angle)

theorem center_add_polarCoord_symm_eq_circleMap (center : ℂ) (radius angle : ℝ) :
    center + Complex.polarCoord.symm (radius, angle) =
      circleMap center radius angle := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

theorem weightedCircleEnergy_eq (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (center : ℂ) (radius : ℝ) :
    weightedCircleEnergy f center radius =
      ENNReal.ofReal radius * angularCircleEnergy f center radius := by
  change (∫⁻ angle in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal radius *
        f (center + Complex.polarCoord.symm (radius, angle))) = _
  simp_rw [center_add_polarCoord_symm_eq_circleMap]
  rw [lintegral_const_mul'' (ENNReal.ofReal radius)]
  · rfl
  exact (hf.comp (measurable_circleMap center radius)).aemeasurable.restrict

theorem angularCircleEnergy_lt_top_of_scaled_lt_top (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) (center : ℂ) {radius : ℝ} (radius_pos : 0 < radius)
    (hscaled : ENNReal.ofReal radius * weightedCircleEnergy f center radius < ∞) :
    angularCircleEnergy f center radius < ∞ := by
  have radius_ne_zero : ENNReal.ofReal radius ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr radius_pos)
  have weighted_lt_top : weightedCircleEnergy f center radius < ∞ := by
    rcases ENNReal.mul_lt_top_iff.mp hscaled with h | h | h
    · exact h.2
    · exact False.elim (radius_ne_zero h)
    · rw [h]
      exact ENNReal.zero_lt_top
  rw [weightedCircleEnergy_eq f hf center radius] at weighted_lt_top
  rcases ENNReal.mul_lt_top_iff.mp weighted_lt_top with h | h | h
  · exact h.2
  · exact False.elim (radius_ne_zero h)
  · rw [h]
    exact ENNReal.zero_lt_top

theorem scaledWeightedCircleEnergy_toReal (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (center : ℂ) {radius : ℝ} (radius_nonneg : 0 ≤ radius) :
    (ENNReal.ofReal radius * weightedCircleEnergy f center radius).toReal =
      radius ^ 2 * (angularCircleEnergy f center radius).toReal := by
  rw [weightedCircleEnergy_eq f hf center radius]
  rw [← mul_assoc, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal radius_nonneg]
  ring

namespace JordanInsideRiemannData

theorem exists_shrinking_radii_real_angular_energy_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) :
    ∃ radii : ℕ → ℝ,
      (∀ n, radii n ∈ shrinkingAnnulus n) ∧
      Tendsto radii atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        angularCircleEnergy (diskDerivEnergyDensity data.complexInverseMap)
          center (radii n) < ∞) ∧
      Tendsto
        (fun n ↦ (radii n) ^ 2 *
          (angularCircleEnergy (diskDerivEnergyDensity data.complexInverseMap)
            center (radii n)).toReal) atTop (𝓝 0) := by
  obtain ⟨radii, radii_mem, radii_tendsto, scaled_energy_tendsto⟩ :=
    data.exists_shrinking_radii_scaled_energy_tendsto_zero center
  refine ⟨radii, radii_mem, radii_tendsto, ?_, ?_⟩
  · filter_upwards [scaled_energy_tendsto.eventually_lt_const ENNReal.zero_lt_top] with n hn
    apply angularCircleEnergy_lt_top_of_scaled_lt_top _
      (diskDerivEnergyDensity_measurable data.complexInverseMap) center _ hn
    exact shrinkingAnnulus_subset_Ioi n (radii_mem n)
  · have toReal_tendsto :
        Tendsto
          (ENNReal.toReal ∘ fun n ↦ ENNReal.ofReal (radii n) *
            weightedCircleEnergy (diskDerivEnergyDensity data.complexInverseMap)
              center (radii n)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal (by simp)).comp scaled_energy_tendsto
    convert toReal_tendsto using 1
    ext n
    rw [Function.comp_apply]
    rw [scaledWeightedCircleEnergy_toReal _
      (diskDerivEnergyDensity_measurable data.complexInverseMap) center]
    exact (shrinkingAnnulus_subset_Ioi n (radii_mem n)).le

end JordanInsideRiemannData

end Submission
