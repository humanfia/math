-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIPhysicalFlux.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIPhysicalFlux.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux

/-! # The normalized meridian pair on the moving type-II boundary -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians

open Set Metric Filter Topology MeasureTheory TypeIISurface TypeIIFlux
open scoped ContDiff ComplexConjugate

noncomputable section

def unitVector (p : ℂ × ℝ) : ℂ × ℝ := ‖WithLp.toLp 2 p‖⁻¹ • p

private theorem toLp_ne_zero {p : ℂ × ℝ} (h : p ≠ 0) : WithLp.toLp 2 p ≠ 0 :=
  by simpa using h

theorem smooth_unitVector {p : ℂ × ℝ} (h : p ≠ 0) : ContDiffAt ℝ ∞ unitVector p := by
  have hc : ContDiffAt ℝ ∞ (WithLp.toLp 2 : ℂ × ℝ → V) p :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.contDiffAt
  exact (((contDiffAt_norm ℝ (toLp_ne_zero h)).comp p hc).inv
    (norm_ne_zero_iff.mpr (toLp_ne_zero h))).smul contDiffAt_id

theorem unitVector_leaf (v : ℂ) : unitVector (leaf v) = leaf v := by
  have he := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (leaf v))
  change ‖WithLp.toLp 2 (leaf v)‖^2 = ‖horiz v‖^2 + ‖height v‖^2 at he
  rw [Real.norm_eq_abs, sq_abs, on_sphere] at he
  have h : ‖WithLp.toLp 2 (leaf v)‖ = 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 (leaf v))]
  simp [unitVector, h]

/-- Physical sphere meridian normalized in the Euclidean metric of the page. -/
def pegSphere (p : V) : ℂ × ℝ := unitVector (pegVector p)

theorem smooth_pegSphere {p : V} (h : p ≠ peg) : ContDiffAt ℝ ∞ pegSphere p :=
  (smooth_unitVector (pegVector_ne_zero h)).comp _ smooth_pegVector.contDiffAt

theorem pegSphere_front {p : V} (h : (pegSphere p).2 ≤ 0) (hp : p ≠ peg) :
    axial =ᶠ[𝓝 p.fst] fun _ ↦ 1 := by
  apply axial_locally_constant
  change ‖WithLp.toLp 2 (pegVector p)‖⁻¹ * (pegVector p).2 ≤ 0 at h
  exact nonpos_of_mul_nonpos_right h
    (inv_pos.mpr (norm_pos_iff.mpr (toLp_ne_zero (pegVector_ne_zero hp))))

theorem pegSphere_left {w : ℂ} (h : ‖left w‖ ≤ 1) : pegSphere (surface w) = leaf (left w) := by
  rw [pegSphere, pegVector_left h, unitVector_leaf]

theorem pegSphere_right {w : ℂ} (h : ‖right w‖ ≤ 1) : pegSphere (surface w) = leaf (right w) := by
  rw [pegSphere, pegVector_right h, unitVector_leaf]

theorem pegSphere_upper {p : V} (h : p.snd = 1) : 0 ≤ (pegSphere p).2 := by
  change 0 ≤ ‖WithLp.toLp 2 (pegVector p)‖⁻¹ * (pegVector p).2
  rw [peg_height_one h, mul_one]
  positivity

def turns (s : ℝ) := Complex.exp ((2*Real.pi*s : ℝ)*Complex.I)

theorem smooth_turns : ContDiff ℝ ∞ turns :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const)

private theorem phase_exp (q : ℂ) :
    Complex.exp (q*Complex.I) / (‖Complex.exp (q*Complex.I)‖ : ℂ) =
      Complex.exp ((q.re : ℂ)*Complex.I) := by
  rw [div_eq_iff (by exact_mod_cast (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))),
    Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

/-- A lift of the actual corrected meridian phase of the moving center. -/
def lift (w : ℂ) := ((cover w).1.re - correction (surface w).fst) / (2*Real.pi)

theorem smooth_lift : ContDiff ℝ ∞ lift := by
  have hf : ContDiff ℝ ∞ (fun p : V ↦ p.fst) :=
    contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).contDiff
  exact ((Complex.reCLM.contDiff.comp smooth_cover.fst).sub
    (smooth_correction.comp (hf.comp smooth_surface))).div_const _

theorem lift_projects (w : ℂ) : turns (lift w) = axial (surface w).fst := by
  unfold turns lift axial
  have hc (a : ℝ) : 2 * Real.pi * (a / (2 * Real.pi)) = a := by
    field_simp [Real.pi_ne_zero]
  rw [hc]
  rw [show (surface w).fst = Complex.exp ((cover w).1*Complex.I) from rfl, phase_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem lift_left {w : ℂ} (h : ‖left w‖ ≤ 1) : lift w = 0 := by
  simp [lift, correction_left h, cover_left h]

theorem lift_right {w : ℂ} (h : ‖right w‖ ≤ 1) : lift w = 1 := by
  have hw := (norm_right w) ▸ h
  rw [lift, correction_right h, cover_right hw]
  simp [Real.pi_ne_zero]

def boundarySphere (w : ℂ) : ℂ × ℝ := pegSphere (surface w)

theorem smooth_boundarySphere : ContDiff ℝ ∞ boundarySphere :=
  contDiff_iff_contDiffAt.mpr fun w ↦ (smooth_pegSphere (misses_peg w)).comp w smooth_surface.contDiffAt

def boundaryDensity (w : ℂ) := weight (boundarySphere w) * jacobian (stereo ∘ boundarySphere) w

theorem weight_upper {p : ℂ × ℝ} (h : 0 ≤ p.2) : weight p = 0 := by
  have h0 : southWeight p = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
  simp [weight, h0]

private theorem near_sheet {f : ℂ → ℂ} {w : ℂ} (hf : Continuous f) (h : ‖f w‖ < 1)
    (hl : ∀ v, ‖f v‖ ≤ 1 → boundarySphere v = leaf (f v))
    (hs : ∀ v, ‖f v‖ ≤ 1 → sphereCoord v = leaf (f v)) :
    boundarySphere =ᶠ[𝓝 w] sphereCoord := by
  filter_upwards [(hf.norm.isOpen_preimage _ isOpen_Iio).mem_nhds h] with v hv
  exact (hl v (le_of_lt hv)).trans (hs v (le_of_lt hv)).symm

private theorem density_congr {w : ℂ} (h : boundarySphere =ᶠ[𝓝 w] sphereCoord) :
    boundaryDensity w = density w := by
  have he := h.fun_comp stereo
  unfold boundaryDensity density jacobian
  rw [h.eq_of_nhds, he.fderiv_eq]

theorem boundaryDensity_eq (w : ℂ) : boundaryDensity w = kernel (left w) - kernel (right w) := by
  rw [← density_eq]
  rcases lt_or_ge (‖left w‖) 1 with hl | hl
  · exact density_congr (near_sheet smooth_left.continuous hl (fun _ ↦ pegSphere_left)
      (fun _ ↦ sphere_left))
  rcases lt_or_ge (‖right w‖) 1 with hr | hr
  · exact density_congr (near_sheet smooth_right.continuous hr (fun _ ↦ pegSphere_right)
      (fun _ ↦ sphere_right))
  · have h : (surface w).snd = 1 := by
      rw [surface, cover_else hl ((norm_right w) ▸ hr)]
      rfl
    simp [boundaryDensity, density, boundarySphere, weight_upper (pegSphere_upper h),
      sphere_else hl hr, weight_north]

theorem lift_density (w : ℂ) : lift w * boundaryDensity w = -kernel (right w) := by
  have hs := separation w
  rw [← norm_right] at hs
  rcases le_total (‖left w‖) 1 with hl | hl
  · simp [lift_left hl, kernel_zero (by linarith : 1/4 ≤ ‖right w‖)]
  rcases le_total (‖right w‖) 1 with hr | hr
  · simp [lift_right hr, boundaryDensity_eq, kernel_zero (by linarith : 1/4 ≤ ‖left w‖)]
  · simp [boundaryDensity_eq, kernel_zero (by linarith : 1/4 ≤ ‖left w‖),
      kernel_zero (by linarith : 1/4 ≤ ‖right w‖)]

theorem integral_lift_density : (∫ w, lift w * boundaryDensity w) = -1 := by
  simp_rw [lift_density]
  rw [integral_neg, TypeIIFlux.integral_right, kernel_integral]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIMeridians
