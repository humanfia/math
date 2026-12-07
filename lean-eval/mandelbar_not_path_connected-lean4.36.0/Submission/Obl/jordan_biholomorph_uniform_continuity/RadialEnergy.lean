import Submission.Port.RealIrreducible
import Submission.Obl.jordan_biholomorph_uniform_continuity.Area

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set MeasureTheory Metric
open scoped ENNReal

/-- A finite radial integral has arbitrarily small logarithmically weighted slices. -/
lemma exists_small_weighted_slice {F : ℝ → ℝ≥0∞} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hF : (∫⁻ r in Ioo 0 R, F r) < ⊤) :
    ∃ r ∈ Ioo 0 R, ENNReal.ofReal r * F r < ENNReal.ofReal ε := by
  by_contra! h
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 R) :
      ENNReal.ofReal r⁻¹ ≤ (ENNReal.ofReal ε)⁻¹ * F r := by
    rw [ENNReal.ofReal_inv_of_pos hr.1]
    have hi := (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hr.1).ne'
      ENNReal.ofReal_ne_top).mpr (h r hr)
    calc
      (ENNReal.ofReal r)⁻¹ = (ENNReal.ofReal ε)⁻¹ *
          ((ENNReal.ofReal r)⁻¹ * ENNReal.ofReal ε) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hε0 ENNReal.ofReal_ne_top, mul_one]
      _ ≤ (ENNReal.ofReal ε)⁻¹ * F r := mul_le_mul_right hi _
  have hfinite : (∫⁻ r in Ioo 0 R, ENNReal.ofReal r⁻¹) < ⊤ := by
    calc
      _ ≤ ∫⁻ r in Ioo 0 R, (ENNReal.ofReal ε)⁻¹ * F r :=
        setLIntegral_mono' measurableSet_Ioo hbound
      _ = (ENNReal.ofReal ε)⁻¹ * ∫⁻ r in Ioo 0 R, F r :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hε0)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hε0).lt_top hF
  have hint : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo 0 R) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal ?_).mpr hfinite
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact le_of_lt (inv_pos.mpr hr.1)
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) hR).mp
    (show IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 R) from by
      simpa only [Real.rpow_neg_one] using hint)
  exact (lt_irrefl (-1 : ℝ)) hbad

/-- Polar-coordinate expression for the energy about any chosen center. -/
lemma polar_lintegral (G : ℂ → ℝ≥0∞) (hG : Measurable G) (x : ℂ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (x + Complex.polarCoord.symm (r, θ))) =
      ∫⁻ z, G z := by
  have hp : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * G (x + Complex.polarCoord.symm p)) :=
    ENNReal.measurable_ofReal.comp measurable_fst |>.mul
      (hG.comp ((continuous_const.add hp).measurable))
  calc
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * G (x + Complex.polarCoord.symm (r, θ)) := by
      congr 1
      funext r
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 * G (x + Complex.polarCoord.symm p) :=
      (setLIntegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ z, G (x + z) := Complex.lintegral_comp_polarCoord_symm (fun z => G (x + z))
    _ = ∫⁻ z, G z := lintegral_add_left_eq_self G x

/-- Finite planar energy yields small circular energy on some circle arbitrarily close to a point. -/
lemma exists_small_circle_energy {G : ℂ → ℝ≥0∞} (hG : Measurable G)
    (hfinite : (∫⁻ z, G z) < ⊤) (x : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ENNReal.ofReal r ^ 2 *
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, G (x + Complex.polarCoord.symm (r, θ))) <
        ENNReal.ofReal ε := by
  have hi : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (x + Complex.polarCoord.symm (r, θ))) < ⊤ := by
    rwa [polar_lintegral G hG x]
  obtain ⟨r, hr, hsmall⟩ := exists_small_weighted_slice hR hε
    (lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioi_self) hi)
  exact ⟨r, hr, by simpa only [pow_two, mul_assoc] using hsmall⟩

/-- Squared derivative norm, set to zero off the domain. -/
noncomputable def energyDensity (U : Set ℂ) (f : ℂ → ℂ) : ℂ → ℝ≥0∞ :=
  U.indicator (fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2))

lemma measurable_energyDensity {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : Measurable (energyDensity U f) := by
  classical
  have hc : ContinuousOn (fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hf.deriv hU).continuousOn.norm.pow 2)
  exact hc.measurable_piecewise continuousOn_const hU.measurableSet

lemma lintegral_energyDensity {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    (∫⁻ z, energyDensity U f z) = volume (f '' U) := by
  rw [energyDensity, lintegral_indicator hU.measurableSet, lintegral_norm_deriv_sq hU hf hinj]

/-- The length-area method supplies arbitrarily small circular energy near every point,
including boundary points. The whole circle is integrated, with zero density off the domain. -/
lemma exists_small_circle_deriv_energy {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hb : Bornology.IsBounded (f '' U)) (x : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ENNReal.ofReal r ^ 2 *
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        energyDensity U f (x + Complex.polarCoord.symm (r, θ))) < ENNReal.ofReal ε := by
  apply exists_small_circle_energy (measurable_energyDensity hU hf) _ x hR hε
  rw [lintegral_energyDensity hU hf hinj]
  exact hb.measure_lt_top

end Submission.Obl.jordan_biholomorph_uniform_continuity
