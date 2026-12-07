-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIFlux.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIFlux.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFluxChart
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The integral measuring the two sheets of the type-II switch

Pull back the localized sphere area along the center surface and multiply
by the lift of the normalized angle about the axial tunnel. The two sheet
integrals cancel their common part. Their deck translations differ by one.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux

open Set Metric Filter Topology MeasureTheory TypeIISurface
open scoped ContDiff ComplexConjugate

noncomputable section

def jacobian (f : ℂ → ℂ) (w : ℂ) : ℝ :=
  let D := fderiv ℝ f w
  (D 1).re * (D Complex.I).im - (D 1).im * (D Complex.I).re

/-- The oriented coefficient of the pulled-back area form in the parameter basis (1,i). -/
def density (w : ℂ) : ℝ := weight (sphereCoord w) * jacobian (stereo ∘ sphereCoord) w

/-- Angle around the axial tunnel in turns, lifted through the logarithmic cover. -/
def angle (w : ℂ) : ℝ := (cover w).1.re / (2 * Real.pi)

private def sheetAngle (v : ℂ) : ℝ := (horiz v).re / (2 * Real.pi)

theorem smooth_angle : ContDiff ℝ ∞ angle :=
  (Complex.reCLM.contDiff.comp smooth_cover.fst).div_const _

private theorem sheet_separation (w : ℂ) : 6 ≤ ‖left w‖ + ‖right w‖ := by
  rw [norm_right]
  exact separation w

private theorem stereo_near {f : ℂ → ℂ} {w : ℂ} (hf : Continuous f) (hw : ‖f w‖ < 1/3)
    (hs : ∀ v, ‖f v‖ ≤ 1 → sphereCoord v = leaf (f v)) :
    (stereo ∘ sphereCoord) =ᶠ[𝓝 w] f := by
  filter_upwards [(hf.norm.isOpen_preimage _ isOpen_Iio).mem_nhds hw] with v hv
  have ht : ‖f v‖ < 1/3 := hv
  simp only [Function.comp_apply, hs v (by linarith), stereo_leaf_small ht]

private theorem jac_left (w : ℂ) : jacobian left w = 1 := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) w).add_const (3:ℂ)).fderiv
  change fderiv ℝ left w = ContinuousLinearMap.id ℝ ℂ at h
  simp [jacobian, h]

private theorem jac_right (w : ℂ) : jacobian right w = -1 := by
  have h := ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w
    ((hasFDerivAt_id (𝕜 := ℝ) w).sub_const (3:ℂ))).neg).fderiv
  change fderiv ℝ right w = -(Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.id ℝ ℂ)) at h
  simp [jacobian, h]

private theorem density_left {w : ℂ} (hl : ‖left w‖ ≤ 1) : density w = kernel (left w) := by
  rw [density, sphere_left hl]
  rcases lt_or_ge (‖left w‖) (1/4) with h | h
  · have ht : ‖left w‖ < 1/3 := by linarith
    have he : fderiv ℝ (stereo ∘ sphereCoord) w = fderiv ℝ left w :=
      (stereo_near smooth_left.continuous ht (fun _ ↦ sphere_left)).fderiv_eq
    rw [weight_leaf_small ht]
    unfold jacobian
    rw [he]
    change _ * jacobian left w = _
    rw [jac_left, mul_one]
  · rw [weight_leaf_large h, kernel_zero h, zero_mul]

private theorem density_right {w : ℂ} (hr : ‖right w‖ ≤ 1) : density w = -kernel (right w) := by
  rw [density, sphere_right hr]
  rcases lt_or_ge (‖right w‖) (1/4) with h | h
  · have ht : ‖right w‖ < 1/3 := by linarith
    have he : fderiv ℝ (stereo ∘ sphereCoord) w = fderiv ℝ right w :=
      (stereo_near smooth_right.continuous ht (fun _ ↦ sphere_right)).fderiv_eq
    rw [weight_leaf_small ht]
    unfold jacobian
    rw [he]
    change _ * jacobian right w = _
    rw [jac_right]; ring
  · rw [weight_leaf_large h, kernel_zero h, zero_mul, neg_zero]

theorem density_eq (w : ℂ) : density w = kernel (left w) - kernel (right w) := by
  have hs := sheet_separation w
  rcases le_total (‖left w‖) 1 with hl | hl
  · rw [density_left hl, kernel_zero (show 1/4 ≤ ‖right w‖ by linarith), sub_zero]
  rcases le_total (‖right w‖) 1 with hr | hr
  · rw [density_right hr, kernel_zero (show 1/4 ≤ ‖left w‖ by linarith), zero_sub]
  · simp [density, sphere_else hl hr, weight_north,
      kernel_zero (show 1/4 ≤ ‖left w‖ by linarith),
      kernel_zero (show 1/4 ≤ ‖right w‖ by linarith)]

private def moment (v : ℂ) := sheetAngle v * kernel v

private theorem moment_zero {v : ℂ} (h : 1/4 ≤ ‖v‖) : moment v = 0 := by
  simp [moment, kernel_zero h]

private theorem deck_left {w : ℂ} (hl : ‖left w‖ ≤ 1) : angle w = sheetAngle (left w) := by
  simp [angle, cover_left hl, sheetAngle]

private theorem deck_right {w : ℂ} (hr : ‖right w‖ ≤ 1) : angle w = 1 + sheetAngle (right w) := by
  rw [norm_right] at hr
  simp only [angle, cover_right hr, Complex.add_re, Complex.ofReal_re, sheetAngle, add_div]
  rw [div_self (by positivity : (2:ℝ)*Real.pi ≠ 0)]

private theorem angle_density (w : ℂ) :
    angle w * density w = moment (left w) - moment (right w) - kernel (right w) := by
  have hs := sheet_separation w
  rcases le_total (‖left w‖) 1 with hl | hl
  · have hr : 1/4 ≤ ‖right w‖ := by linarith
    simp [deck_left hl, density_left hl, kernel_zero hr, moment]
  rcases le_total (‖right w‖) 1 with hr | hr
  · rw [deck_right hr, density_right hr, moment_zero (by linarith : 1/4 ≤ ‖left w‖), moment]
    ring
  · have hl' : 1/4 ≤ ‖left w‖ := by linarith
    have hr' : 1/4 ≤ ‖right w‖ := by linarith
    simp [density_eq, moment_zero hl', moment_zero hr', kernel_zero hl', kernel_zero hr']

private theorem integrable_left {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun w ↦ f (left w)) := hf.comp_add_right 3

theorem integrable_right {f : ℂ → ℝ} (hf : Integrable f) :
    Integrable (fun w ↦ f (right w)) := by
  have hn := hf.comp_neg
  have hc := Complex.conjLIE.measurePreserving.integrable_comp_of_integrable hn
  exact hc.comp_sub_right 3

private theorem integral_left (f : ℂ → ℝ) :
    ∫ w, f (left w) = ∫ w, f w := integral_add_right_eq_self f 3

theorem integral_right (f : ℂ → ℝ) :
    ∫ w, f (right w) = ∫ w, f w := by
  calc
    ∫ w, f (right w) = ∫ w : ℂ, f (-conj w) := integral_sub_right_eq_self (fun v : ℂ ↦ f (-conj v)) 3
    _ = ∫ w : ℂ, f (-w) := Complex.conjLIE.measurePreserving.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun v : ℂ ↦ f (-v))
    _ = ∫ w, f w := integral_neg_eq_self _ _

private theorem int_kernel : Integrable kernel :=
  kernel_smooth.continuous.integrable_of_hasCompactSupport kernel_compact

private theorem int_moment : Integrable moment := by
  have hc : Continuous sheetAngle :=
    (Complex.continuous_re.comp smooth_horiz.continuous).div_const _
  exact (hc.mul kernel_smooth.continuous).integrable_of_hasCompactSupport
    (kernel_compact.mul_left)

theorem integrable_density : Integrable density := by
  simp_rw [funext density_eq]
  exact (integrable_left int_kernel).sub (integrable_right int_kernel)

theorem integrable_angle_density : Integrable (fun w ↦ angle w * density w) := by
  simp_rw [funext angle_density]
  exact ((integrable_left int_moment).sub (integrable_right int_moment)).sub
    (integrable_right int_kernel)

/-- The stationary-peg sphere area alone pairs trivially with the full surface. -/
theorem integral_density : ∫ w, density w = 0 := by
  simp_rw [density_eq]
  rw [integral_sub (integrable_left int_kernel) (integrable_right int_kernel),
    integral_left, integral_right, sub_self]

/-- The primitive of the axial meridian distinguishes the two lifts by exactly one turn. -/
theorem integral_angle_density : ∫ w, angle w * density w = -1 := by
  simp_rw [angle_density]
  have hm : Integrable (fun w ↦ moment (left w) - moment (right w)) :=
    (integrable_left int_moment).sub (integrable_right int_moment)
  rw [integral_sub hm
      (integrable_right int_kernel),
    integral_sub (integrable_left int_moment) (integrable_right int_moment),
    integral_left, integral_right, integral_right, kernel_integral, sub_self, zero_sub]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux
