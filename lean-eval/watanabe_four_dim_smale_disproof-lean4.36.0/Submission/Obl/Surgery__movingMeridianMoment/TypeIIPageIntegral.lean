-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIPageIntegral.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIPageIntegral.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageSupport
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The period on the complete Cartesian type-II surgery page -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageIntegral

open Set Metric Filter Topology MeasureTheory Module TypeIISurface TypeIIPush TypeIIMeridians
open TypeIIFlux TypeIICap TypeIICollar TypeIIVertexChart TypeIIVolume
open TypeIIPageCoordinates TypeIIPageSupport
open scoped ContDiff

noncomputable section

private theorem parameter_convex : Convex ℝ parameterInterior := by
  have he : parameterInterior = Complex.reCLM ⁻¹' Ioo (-8) 8 ∩ Complex.imCLM ⁻¹' Ioo (-8) 8 := by
    ext w
    change ((0 < (w.re+8)/16 ∧ (w.re+8)/16 < 1) ∧ (0 < (w.im+8)/16 ∧ (w.im+8)/16 < 1)) ↔
      ((-8 < w.re ∧ w.re < 8) ∧ (-8 < w.im ∧ w.im < 8))
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  rw [he]
  exact (convex_Ioo _ _).linear_preimage Complex.reCLM.toLinearMap |>.inter
    ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

private theorem domain_connected : IsPreconnected domain :=
  (((convex_Ioo _ _).prod parameter_convex).prod (convex_ball (0:ℂ) (1/4))).isPreconnected

variable (K : FilledMotions)

theorem integral_on_domain : ∫ p in domain, chartDensity K p = -1 := by
  have ht : (∫ r in Ioo (0:ℝ) 2, deriv ramp r) = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ smooth_ramp.differentiable (by simp) r)
        ((smooth_ramp.continuous_deriv (by simp)).intervalIntegrable _ _)]
    norm_num [ramp,Real.smoothTransition.one_of_one_le,Real.smoothTransition.zero_of_nonpos]
  have hw : (∫ w in parameterInterior, -kernel (right w)) = -1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w h ↦ by rw [kernel_outside h, neg_zero]), integral_neg, integral_right, kernel_integral]
  have hv : (∫ v in ball (0:ℂ) (1/4), kernel v) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun v h ↦ kernel_zero (le_of_not_gt (mt mem_ball_zero_iff.mpr h))), kernel_integral]
  rw [setIntegral_congr_fun domain_open.measurableSet
    (g := fun p : Chart ↦ (deriv ramp p.1.1 * -kernel (right p.1.2))*kernel p.2)
    (fun p hp ↦ by rw [chart_density_extended K (domain_extended hp), density_formula, lift_density])]
  rw [domain, Measure.volume_eq_prod Domain ℂ, setIntegral_prod_mul
    (fun p : Domain ↦ deriv ramp p.1 * -kernel (right p.2)) kernel, hv, mul_one,
    Measure.volume_eq_prod ℝ ℂ, setIntegral_prod_mul (deriv ramp) (fun w ↦ -kernel (right w)), ht, hw]
  norm_num

/-- Reorder the two real parameters and three spatial coordinates into the
two complex and one real coordinates used for the explicit Jacobian chart. -/
def cartesian : Chart ≃L[ℝ] PageChart :=
  (((ContinuousLinearEquiv.prodComm ℝ ℝ ℂ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℂ)).trans
      (Complex.equivRealProdCLM.prodCongr ((ContinuousLinearEquiv.prodComm ℝ ℝ ℂ).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm))

variable (e : Chart ≃L[ℝ] PageChart)

def rechart : Chart → Chart := e.symm ∘ embed K

def pageDensity (p : Chart) :=
  movingForm K (e p) (fun i ↦ e (productFrame i))

private theorem smooth_rechart : ContDiff ℝ ∞ (rechart K e) := e.symm.contDiff.comp (smooth_embed K)

private theorem chart_det_ne {p : Chart} (hp : p ∈ domain) : (fderiv ℝ (rechart K e) p).det ≠ 0 := by
  let g := rechart K e
  let h := inverse K ∘ e
  have he : e (g p) = embed K p := e.apply_symm_apply _
  have hh : DifferentiableAt ℝ h (g p) :=
    ((smooth_inverse K (he.symm ▸ maps_to_page K hp)).differentiableAt (by simp)).comp _ e.differentiableAt
  have hg := (smooth_rechart K e).differentiable (by simp) p
  have hi : (h ∘ g) =ᶠ[𝓝 p] id := by
    filter_upwards [domain_open.mem_nhds hp] with v hv
    simpa [h,g,rechart] using left_inverse K hv
  have hder : (fderiv ℝ h (g p)).comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ Chart := by
    rw [← fderiv_comp p hh hg, hi.fderiv_eq, fderiv_id]
  have hdet := congrArg ContinuousLinearMap.det hder
  change LinearMap.det (_ ∘ₗ _) = LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp,LinearMap.det_id] at hdet
  intro hz
  change LinearMap.det (fderiv ℝ g p).toLinearMap = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

private theorem chart_det_sign :
    (∀ p ∈ domain, 0 < (fderiv ℝ (rechart K e) p).det) ∨
    (∀ p ∈ domain, (fderiv ℝ (rechart K e) p).det < 0) :=
  domain_connected.mapsTo_Ioi_or_Iio
    (ContinuousLinearMap.continuous_det.comp ((smooth_rechart K e).continuous_fderiv (by simp))).continuousOn
    (fun _ hp ↦ chart_det_ne K e hp)

private theorem form_comp (A : Chart [⋀^Slots]→L[ℝ] ℝ) (L : Chart →L[ℝ] Chart) (F : Slots → Chart) :
    A (fun i ↦ L (F i)) = L.det * A F := by
  let b : Basis Slots ℝ Chart := (Module.finBasisOfFinrankEq ℝ Chart
    (n := 5) (by simp [Chart,Domain,Module.finrank_prod,Complex.finrank_real_complex])).reindex
      (Fintype.equivOfCardEq (by simp))
  have eq := A.toAlternatingMap.eq_smul_basis_det b
  change A.toAlternatingMap (L.toLinearMap ∘ F) = L.det * A.toAlternatingMap F
  rw [eq, smul_apply, smul_apply, b.det_comp]
  change _ * (_ * _) = _ * (_ * _)
  ring

theorem density_change (p : Chart) :
    chartDensity K p = (fderiv ℝ (rechart K e) p).det * pageDensity K e (rechart K e p) := by
  let A := (movingForm K (embed K p)).compContinuousLinearMap (e : Chart →L[ℝ] PageChart)
  have hd : fderiv ℝ (rechart K e) p = (e.symm : PageChart →L[ℝ] Chart).comp
      (fderiv ℝ (embed K) p) :=
    (e.symm.hasFDerivAt.comp p ((smooth_embed K).differentiable (by simp) p).hasFDerivAt).fderiv
  have H := form_comp A (fderiv ℝ (rechart K e) p) productFrame
  have he : e (rechart K e p) = embed K p := e.apply_symm_apply _
  have hv : (fun i ↦ e (fderiv ℝ (rechart K e) p (productFrame i))) =
      (fun i ↦ fderiv ℝ (embed K) p (productFrame i)) := by
    funext i
    simp [hd]
  simp only [A, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearEquiv.coe_coe] at H
  rw [hv] at H
  rw [pageDensity,he]
  exact H

private theorem integral_image :
    (∫ p in e ⁻¹' page K, pageDensity K e p) =
      ∫ p in domain, |(fderiv ℝ (rechart K e) p).det| • pageDensity K e (rechart K e p) := by
  have hu : rechart K e '' domain ⊆ e ⁻¹' page K := by
    rintro _ ⟨u,hu,rfl⟩
    simpa [rechart] using maps_to_page K hu
  have hz : ∀ p ∈ e ⁻¹' page K \ rechart K e '' domain, pageDensity K e p = 0 := by
    intro p hp
    have hn : movingForm K (e p) = 0 := by
      by_contra h
      obtain ⟨v,hv,he⟩ := nonzero_in_image K hp.1 h
      exact hp.2 ⟨v,hv,by simp [rechart,he]⟩
    simp [pageDensity,hn]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    ((compact_page K).isClosed.measurableSet.preimage e.continuous.measurable) hu hz]
  have : (volume : Measure Domain).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℂ]
    infer_instance
  have : (volume : Measure Chart).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod Domain ℂ]
    infer_instance
  apply integral_image_eq_integral_abs_det_fderiv_smul volume domain_open.measurableSet
    (fun p _ ↦ ((smooth_rechart K e).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt)
  exact fun _ hx _ hy h ↦ (left_inverse K).injOn hx hy (e.symm.injective h)

/-- The full Cartesian period on the moving page has absolute value one in
every linear coordinate system, including the parameter–space coordinates. -/
theorem abs_page_integral : |∫ p in e ⁻¹' page K, pageDensity K e p| = 1 := by
  rw [integral_image]
  rcases chart_det_sign K e with h | h
  · rw [setIntegral_congr_fun domain_open.measurableSet (g := chartDensity K)
      (fun p hp ↦ by rw [abs_of_pos (h p hp), smul_eq_mul, ← density_change]), integral_on_domain]
    norm_num
  · rw [setIntegral_congr_fun domain_open.measurableSet (g := fun p ↦ -chartDensity K p)
      (fun p hp ↦ by rw [abs_of_neg (h p hp), smul_eq_mul, neg_mul, ← density_change]),
      integral_neg, integral_on_domain]
    norm_num

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPageIntegral
