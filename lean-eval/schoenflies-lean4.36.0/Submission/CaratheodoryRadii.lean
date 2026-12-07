import Submission.CaratheodoryPolar
import Mathlib.MeasureTheory.Integral.Average

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def shrinkingScale (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)

def shrinkingAnnulus (n : ℕ) : Set ℝ :=
  Set.Ioo (shrinkingScale n) (2 * shrinkingScale n)

theorem shrinkingScale_pos (n : ℕ) : 0 < shrinkingScale n := by
  exact pow_pos (by norm_num) _

theorem shrinkingScale_tendsto_zero :
    Tendsto shrinkingScale atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  change Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0)
  simpa only [pow_succ, zero_mul] using hpow.mul_const (2 : ℝ)⁻¹

theorem shrinkingAnnulus_subset_Ioi (n : ℕ) :
    shrinkingAnnulus n ⊆ Set.Ioi (0 : ℝ) := by
  intro radius radius_mem
  exact (shrinkingScale_pos n).trans radius_mem.1

theorem volume_restrict_Ioi_shrinkingAnnulus (n : ℕ) :
    (volume.restrict (Set.Ioi (0 : ℝ))) (shrinkingAnnulus n) =
      ENNReal.ofReal (shrinkingScale n) := by
  have annulus_measurable : MeasurableSet (shrinkingAnnulus n) := measurableSet_Ioo
  rw [Measure.restrict_apply annulus_measurable]
  rw [inter_eq_left.2 (shrinkingAnnulus_subset_Ioi n)]
  rw [shrinkingAnnulus, Real.volume_Ioo]
  congr 1
  ring

theorem exists_mem_Ioo_scaled_le_two_setLIntegral (f : ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    {scale : ℝ} (scale_pos : 0 < scale) :
    ∃ radius ∈ Set.Ioo scale (2 * scale),
      ENNReal.ofReal radius * f radius ≤
        2 * ∫⁻ x in Set.Ioo scale (2 * scale), f x ∂
          volume.restrict (Set.Ioi (0 : ℝ)) := by
  let radialMeasure := volume.restrict (Set.Ioi (0 : ℝ))
  let annulus := Set.Ioo scale (2 * scale)
  have annulus_subset : annulus ⊆ Set.Ioi (0 : ℝ) := by
    intro radius radius_mem
    exact scale_pos.trans radius_mem.1
  have annulus_measure : radialMeasure annulus = ENNReal.ofReal scale := by
    change (volume.restrict (Set.Ioi (0 : ℝ))) annulus = ENNReal.ofReal scale
    have annulus_measurable : MeasurableSet annulus := measurableSet_Ioo
    rw [Measure.restrict_apply annulus_measurable]
    rw [inter_eq_left.2 annulus_subset]
    change volume (Set.Ioo scale (2 * scale)) = ENNReal.ofReal scale
    rw [Real.volume_Ioo]
    congr 1
    ring
  have measure_ne_zero : radialMeasure annulus ≠ 0 := by
    rw [annulus_measure]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr scale_pos)
  have measure_ne_top : radialMeasure annulus ≠ ∞ := by
    rw [annulus_measure]
    exact ENNReal.ofReal_ne_top
  obtain ⟨radius, radius_mem, radius_energy_le⟩ :=
    exists_le_setLAverage measure_ne_zero measure_ne_top hf.restrict
  refine ⟨radius, radius_mem, ?_⟩
  rw [setLAverage_eq, annulus_measure] at radius_energy_le
  have radius_le : ENNReal.ofReal radius ≤ 2 * ENNReal.ofReal scale := by
    calc
      ENNReal.ofReal radius ≤ ENNReal.ofReal (2 * scale) :=
        ENNReal.ofReal_le_ofReal radius_mem.2.le
      _ = 2 * ENNReal.ofReal scale := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num
  calc
    ENNReal.ofReal radius * f radius ≤
        ENNReal.ofReal radius *
          ((∫⁻ x in annulus, f x ∂radialMeasure) / ENNReal.ofReal scale) :=
      mul_le_mul_right radius_energy_le _
    _ ≤ (2 * ENNReal.ofReal scale) *
          ((∫⁻ x in annulus, f x ∂radialMeasure) / ENNReal.ofReal scale) :=
      mul_le_mul_left radius_le _
    _ = 2 * ∫⁻ x in annulus, f x ∂radialMeasure := by
      rw [mul_assoc, ENNReal.mul_div_cancel
        (ne_of_gt (ENNReal.ofReal_pos.mpr scale_pos)) ENNReal.ofReal_ne_top]

theorem exists_shrinking_radii_scaled_energy_tendsto_zero (f : ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hfinite : (∫⁻ radius in Set.Ioi (0 : ℝ), f radius) < ∞) :
    ∃ radii : ℕ → ℝ,
      (∀ n, radii n ∈ shrinkingAnnulus n) ∧
      Tendsto radii atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ENNReal.ofReal (radii n) * f (radii n)) atTop (𝓝 0) := by
  choose radii radii_mem radii_energy_le using fun n ↦
    exists_mem_Ioo_scaled_le_two_setLIntegral f hf (shrinkingScale_pos n)
  refine ⟨radii, radii_mem, ?_, ?_⟩
  · apply squeeze_zero
    · intro n
      exact (shrinkingAnnulus_subset_Ioi n (radii_mem n)).le
    · intro n
      exact (radii_mem n).2.le
    · simpa using shrinkingScale_tendsto_zero.const_mul 2
  · have annulus_measure_tendsto :
        Tendsto
          (fun n ↦ (volume.restrict (Set.Ioi (0 : ℝ))) (shrinkingAnnulus n))
          atTop (𝓝 0) := by
      simpa only [volume_restrict_Ioi_shrinkingAnnulus, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal shrinkingScale_tendsto_zero
    have annulus_energy_tendsto :
        Tendsto
          (fun n ↦ ∫⁻ radius in shrinkingAnnulus n, f radius ∂
            volume.restrict (Set.Ioi (0 : ℝ))) atTop (𝓝 0) :=
      tendsto_setLIntegral_zero hfinite.ne annulus_measure_tendsto
    have doubled_energy_tendsto :
        Tendsto
          (fun n ↦ 2 * ∫⁻ radius in shrinkingAnnulus n, f radius ∂
            volume.restrict (Set.Ioi (0 : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul annulus_energy_tendsto (by simp)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      doubled_energy_tendsto (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall radii_energy_le)

namespace JordanInsideRiemannData

theorem exists_shrinking_radii_scaled_energy_tendsto_zero
    {r : UnitSphere → Plane} {domains : JordanDomainData r}
    (data : JordanInsideRiemannData domains) (center : ℂ) :
    ∃ radii : ℕ → ℝ,
      (∀ n, radii n ∈ shrinkingAnnulus n) ∧
      Tendsto radii atTop (𝓝 0) ∧
      Tendsto
        (fun n ↦ ENNReal.ofReal (radii n) *
          weightedCircleEnergy (diskDerivEnergyDensity data.complexInverseMap)
            center (radii n)) atTop (𝓝 0) := by
  apply Submission.exists_shrinking_radii_scaled_energy_tendsto_zero
  · exact weightedCircleEnergy_aemeasurable _
      (diskDerivEnergyDensity_measurable data.complexInverseMap) center
  · rw [lintegral_weightedCircleEnergy _
      (diskDerivEnergyDensity_measurable data.complexInverseMap) center]
    rw [lintegral_diskDerivEnergyDensity]
    exact data.complexInverseMap_deriv_energy_lt_top

end JordanInsideRiemannData

end Submission
