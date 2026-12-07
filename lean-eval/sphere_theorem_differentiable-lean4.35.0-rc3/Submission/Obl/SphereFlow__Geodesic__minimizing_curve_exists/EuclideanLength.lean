import Mathlib

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate speeds of curves that are C1 on a closed interval are integrable, even though
the unrestricted derivative at the endpoints need not agree with its within derivative. -/
theorem integrableOn_speed
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : ContinuousOn g U)
    {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) U) :
    IntegrableOn (fun t => Real.sqrt (g (σ t) (deriv σ t) (deriv σ t))) (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hd := hσ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hc : ContinuousOn
      (fun t => Real.sqrt (g (σ t) (derivWithin σ (Icc a b) t) (derivWithin σ (Icc a b) t)))
      (Icc a b) := (((hg.comp hσ.continuousOn himage).clm_apply hd).clm_apply hd).sqrt
  apply hc.integrableOn_Icc.congr
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- A scalar function whose differential has dual norm at most one changes by at most the
coordinate Riemannian length along a C1 competitor. -/
theorem scalar_sub_le_length
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContinuousOn g U) {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U)
    (hdF : ∀ z ∈ U, ∀ v, |fderiv ℝ F z v| ≤ Real.sqrt (g z v v))
    {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) U) :
    |F (σ b) - F (σ a)| ≤
      ∫ t in a..b, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)) := by
  have hi : IntervalIntegrable (fun t => Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)))
      volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using integrableOn_speed hg hab hσ himage
  have hdiff (t : ℝ) (ht : t ∈ Ioo a b) : DifferentiableAt ℝ σ t :=
    (hσ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  have hchain (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (F ∘ σ) (fderiv ℝ F (σ t) (deriv σ t)) t :=
    ((hF.contDiffAt (hU.mem_nhds (himage ⟨ht.1.le, ht.2.le⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hdiff t ht).hasDerivAt
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (hF.continuousOn.comp hσ.continuousOn himage)
    (fun t ht => (hchain t ht).differentiableAt.differentiableWithinAt)
    (Filter.Eventually.of_forall (fun t ht => by
      rw [(hchain t ht).deriv, Real.norm_eq_abs]
      exact hdF (σ t) (himage ⟨ht.1.le, ht.2.le⟩) (deriv σ t))) hi
  simpa only [Function.comp_apply, Real.norm_eq_abs] using h

/-- A uniform lower bound on the metric controls ordinary displacement along a competitor. -/
theorem norm_sub_le_length
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : ContinuousOn g U)
    {c : ℝ} (hc : 0 < c)
    (hcoerce : ∀ z ∈ U, ∀ v, c * ‖v‖ ≤ Real.sqrt (g z v v))
    {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) U) :
    c * ‖σ b - σ a‖ ≤ ∫ t in a..b, Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)) := by
  have hi : IntervalIntegrable (fun t => Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)))
      volume a b := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using integrableOn_speed hg hab hσ himage
  have hdiff (t : ℝ) (ht : t ∈ Ioo a b) : DifferentiableAt ℝ σ t :=
    (hσ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp)
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖deriv σ t‖ ≤ Real.sqrt (g (σ t) (deriv σ t) (deriv σ t)) / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hcoerce (σ t) (himage ⟨ht.1.le, ht.2.le⟩) (deriv σ t)
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab hσ.continuousOn
    (fun t ht => (hdiff t ht).differentiableWithinAt)
    (Filter.Eventually.of_forall hbound) (hi.div_const c)
  rw [intervalIntegral.integral_div] at h
  simpa only [mul_comm] using (le_div_iff₀ hc).mp h

end CoordinateLength
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
