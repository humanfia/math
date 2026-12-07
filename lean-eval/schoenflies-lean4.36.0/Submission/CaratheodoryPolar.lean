import Submission.Caratheodory
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ENNReal NNReal Topology Real

namespace Submission

noncomputable def weightedCircleEnergy (f : ℂ → ℝ≥0∞) (center : ℂ)
    (radius : ℝ) : ℝ≥0∞ :=
  ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal radius * f (center + Complex.polarCoord.symm (radius, angle))

theorem lintegral_weightedCircleEnergy (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (center : ℂ) :
    (∫⁻ radius in Set.Ioi (0 : ℝ), weightedCircleEnergy f center radius) =
      ∫⁻ z, f z := by
  let integrand : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal p.1 * f (center + Complex.polarCoord.symm p)
  have hprod :
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
          (volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Complex.polarCoord_target]
  have htargets : polarCoord.target = Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    rfl
  have hpolar : AEMeasurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p)
      ((volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target) :=
    Complex.polarCoord.continuousOn_symm.aemeasurable
      Complex.polarCoord.open_target.measurableSet
  have hintegrand : AEMeasurable integrand
      ((volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target) := by
    dsimp [integrand]
    exact measurable_fst.ennreal_ofReal.aemeasurable.mul
      (hf.comp_aemeasurable (measurable_const.aemeasurable.add hpolar))
  calc
    (∫⁻ radius in Set.Ioi (0 : ℝ), weightedCircleEnergy f center radius) =
        ∫⁻ radius,
          (∫⁻ angle, integrand (radius, angle) ∂
            volume.restrict (Set.Ioo (-Real.pi) Real.pi)) ∂
              volume.restrict (Set.Ioi (0 : ℝ)) := by
      rfl
    _ = ∫⁻ p, integrand p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [lintegral_prod integrand (hprod ▸ hintegrand)]
    _ = ∫⁻ p in Complex.polarCoord.target, integrand p := by rw [hprod]
    _ = ∫⁻ z : ℂ, f (center + z) := by
      rw [← htargets]
      simpa only [integrand, smul_eq_mul] using
        (Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ f (center + z)))
    _ = ∫⁻ z : ℂ, f z := lintegral_add_left_eq_self f center

theorem weightedCircleEnergy_aemeasurable (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (center : ℂ) :
    AEMeasurable (weightedCircleEnergy f center)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let integrand : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal p.1 * f (center + Complex.polarCoord.symm p)
  have hprod :
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
          (volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Complex.polarCoord_target]
  have hpolar : AEMeasurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p)
      ((volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target) :=
    Complex.polarCoord.continuousOn_symm.aemeasurable
      Complex.polarCoord.open_target.measurableSet
  have hintegrand : AEMeasurable integrand
      ((volume : Measure (ℝ × ℝ)).restrict Complex.polarCoord.target) := by
    dsimp [integrand]
    exact measurable_fst.ennreal_ofReal.aemeasurable.mul
      (hf.comp_aemeasurable (measurable_const.aemeasurable.add hpolar))
  have hintegrand_prod : AEMeasurable integrand
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := hprod ▸ hintegrand
  change AEMeasurable
    (fun radius ↦ ∫⁻ angle in Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal radius *
        f (center + Complex.polarCoord.symm (radius, angle)))
      (volume.restrict (Set.Ioi (0 : ℝ)))
  simpa only [integrand] using hintegrand_prod.lintegral_prod_right'

theorem ae_weightedCircleEnergy_lt_top (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    (hfinite : (∫⁻ z, f z) < ∞) (center : ℂ) :
    ∀ᵐ radius : ℝ ∂volume.restrict (Set.Ioi 0),
      weightedCircleEnergy f center radius < ∞ := by
  apply ae_lt_top' (weightedCircleEnergy_aemeasurable f hf center)
  rw [lintegral_weightedCircleEnergy f hf center]
  exact hfinite.ne

theorem ae_weightedCircleEnergy_lt_top_on_Ioo (f : ℂ → ℝ≥0∞)
    (hf : Measurable f) (hfinite : (∫⁻ z, f z) < ∞) (center : ℂ)
    (bound : ℝ) :
    ∀ᵐ radius : ℝ ∂volume.restrict (Set.Ioo 0 bound),
      weightedCircleEnergy f center radius < ∞ := by
  apply (ae_weightedCircleEnergy_lt_top f hf hfinite center).filter_mono
  apply ae_mono
  exact Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl

noncomputable def diskDerivEnergyDensity (f : ℂ → ℂ) : ℂ → ℝ≥0∞ :=
  (Metric.ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2))

theorem diskDerivEnergyDensity_measurable (f : ℂ → ℂ) :
    Measurable (diskDerivEnergyDensity f) := by
  apply Measurable.indicator _ measurableSet_ball
  exact ((measurable_deriv f).norm.pow_const 2).ennreal_ofReal

theorem lintegral_diskDerivEnergyDensity (f : ℂ → ℂ) :
    (∫⁻ z, diskDerivEnergyDensity f z) =
      ∫⁻ z in Metric.ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
  exact lintegral_indicator measurableSet_ball _

namespace JordanInsideRiemannData

theorem ae_weightedCircleEnergy_lt_top {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideRiemannData domains)
    (center : ℂ) :
    ∀ᵐ radius : ℝ ∂volume.restrict (Set.Ioi 0),
      weightedCircleEnergy (diskDerivEnergyDensity data.complexInverseMap)
        center radius < ∞ := by
  apply Submission.ae_weightedCircleEnergy_lt_top _
    (diskDerivEnergyDensity_measurable data.complexInverseMap) _ center
  rw [lintegral_diskDerivEnergyDensity]
  exact data.complexInverseMap_deriv_energy_lt_top

theorem ae_weightedCircleEnergy_lt_top_on_Ioo {r : UnitSphere → Plane}
    {domains : JordanDomainData r} (data : JordanInsideRiemannData domains)
    (center : ℂ) (bound : ℝ) :
    ∀ᵐ radius : ℝ ∂volume.restrict (Set.Ioo 0 bound),
      weightedCircleEnergy (diskDerivEnergyDensity data.complexInverseMap)
        center radius < ∞ := by
  apply Submission.ae_weightedCircleEnergy_lt_top_on_Ioo _
    (diskDerivEnergyDensity_measurable data.complexInverseMap) _ center bound
  rw [lintegral_diskDerivEnergyDensity]
  exact data.complexInverseMap_deriv_energy_lt_top

end JordanInsideRiemannData

end Submission
