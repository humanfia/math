import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.HolomorphicArea

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

theorem volume_real_closedAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    volume.real (closedAnnulus r R) = π * (R ^ 2 - r ^ 2) := by
  have h := integral_holomorphic_closedAnnulus (f := fun _ => (1 : ℂ)) hr hrR
    analyticOnNhd_const
  simpa only [integral_const, measureReal_restrict_apply MeasurableSet.univ,
    univ_inter, real_smul, mul_one, ofReal_re] using congrArg Complex.re h

theorem inv_mem_closedAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {z : ℂ} (hz : z ∈ closedAnnulus r R) : z⁻¹ ∈ closedAnnulus R⁻¹ r⁻¹ := by
  obtain ⟨hzr, hzR⟩ := closedAnnulus_norm.mp hz
  rw [closedAnnulus_norm, norm_inv]
  exact ⟨(inv_le_inv₀ (hr.trans_le hrR) (hr.trans_le hzr)).mpr hzR,
    (inv_le_inv₀ (hr.trans_le hzr) hr).mpr hzr⟩

theorem inv_image_closedAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (fun z : ℂ => z⁻¹) '' closedAnnulus r R = closedAnnulus R⁻¹ r⁻¹ := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact inv_mem_closedAnnulus hr hrR hz
  · intro z hz
    refine ⟨z⁻¹, ?_, inv_inv z⟩
    have h := inv_mem_closedAnnulus (inv_pos.mpr (hr.trans_le hrR))
      ((inv_le_inv₀ (hr.trans_le hrR) hr).mpr hrR) hz
    simpa only [inv_inv] using h

/-- Inversion's real Jacobian is the fourth inverse power of the radius. -/
theorem det_fderiv_inv_abs {z : ℂ} (hz : z ≠ 0) :
    |(fderiv ℝ (fun w : ℂ => w⁻¹) z).det| = ‖z‖⁻¹ ^ 4 := by
  rw [RS.Abel.det_fderiv_eq_normSq_deriv (differentiableAt_inv hz),
    abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
  simp [deriv_inv, norm_pow]
  ring

/-- Change variables by inversion in an annulus. -/
theorem integral_inv_closedAnnulus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (f : ℂ → F) :
    (∫ z in closedAnnulus r R, (‖z‖⁻¹ ^ 4 : ℝ) • f z⁻¹) =
      ∫ w in closedAnnulus R⁻¹ r⁻¹, f w := by
  have hn (z : ℂ) (hz : z ∈ closedAnnulus r R) : z ≠ 0 := by
    have hp := hr.trans_le (closedAnnulus_norm.mp hz).1
    exact norm_pos_iff.mp hp
  have hd (z : ℂ) (hz : z ∈ closedAnnulus r R) :
      HasFDerivWithinAt (fun w : ℂ => w⁻¹)
        (fderiv ℝ (fun w : ℂ => w⁻¹) z) (closedAnnulus r R) z := by
    have hc : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) z := differentiableAt_inv (hn z hz)
    exact (hc.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn (fun z : ℂ => z⁻¹) (closedAnnulus r R) := inv_injective.injOn
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
    (isCompact_closedAnnulus r R).measurableSet hd hi f
  rw [inv_image_closedAnnulus hr hrR] at h
  rw [h]
  apply setIntegral_congr_fun (isCompact_closedAnnulus r R).measurableSet
  intro z hz
  dsimp only
  rw [det_fderiv_inv_abs (hn z hz)]

/-- The elementary inverse fourth moment of area on an annulus. -/
theorem integral_inv_norm_four {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ z in closedAnnulus r R, ‖z‖⁻¹ ^ 4) = π * (r⁻¹ ^ 2 - R⁻¹ ^ 2) := by
  have h := integral_inv_closedAnnulus hr hrR (fun _ : ℂ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const,
    measureReal_restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [h]
  exact volume_real_closedAnnulus (inv_pos.mpr (hr.trans_le hrR))
    ((inv_le_inv₀ (hr.trans_le hrR) hr).mpr hrR)

/-- A holomorphic function evaluated at the inverse coordinate has a
weighted area mean determined by its value at the origin. -/
theorem integral_inv_holomorphic_moment {h : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hh : AnalyticOnNhd ℂ h (closedBall 0 r⁻¹)) :
    (∫ z in closedAnnulus r R, (‖z‖⁻¹ ^ 4 : ℝ) • h z⁻¹) =
      (π * (r⁻¹ ^ 2 - R⁻¹ ^ 2) : ℝ) * h 0 := by
  rw [integral_inv_closedAnnulus hr hrR]
  exact integral_holomorphic_closedAnnulus (inv_pos.mpr (hr.trans_le hrR))
    ((inv_le_inv₀ (hr.trans_le hrR) hr).mpr hrR) hh

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
