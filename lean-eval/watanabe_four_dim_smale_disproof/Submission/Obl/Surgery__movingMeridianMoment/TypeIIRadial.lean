-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIRadial.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIRadial.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIISurface
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A smooth radial sphere map and its normalized area kernel

The polar angle of the image changes from zero to π in an annulus contained
in the quarter disk. The pullback of the ordinary sphere area is compactly
supported and its normalization follows from integration in polar coordinates.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIRadial

open Set Metric Topology Filter MeasureTheory Real
open scoped ContDiff

noncomputable section

def latitude (s : ℝ) := π * Real.smoothTransition (64*s-1)
def altitude (s : ℝ) := -Real.cos (latitude s)
def stretch (s : ℝ) := Real.sin (latitude s) / Real.sqrt s

theorem smooth_latitude : ContDiff ℝ ∞ latitude := contDiff_const.mul
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem smooth_altitude : ContDiff ℝ ∞ altitude := (Real.contDiff_cos.comp smooth_latitude).neg

private theorem latitude_lo {s : ℝ} (h : s ≤ 1/64) : latitude s = 0 := by
  simp [latitude, Real.smoothTransition.zero_of_nonpos (show 64*s-1 ≤ 0 by linarith)]

private theorem latitude_hi {s : ℝ} (h : 1/32 ≤ s) : latitude s = π := by
  simp [latitude, Real.smoothTransition.one_of_one_le (show 1 ≤ 64*s-1 by linarith)]

private theorem altitude_lo {s : ℝ} (h : s ≤ 1/64) : altitude s = -1 := by simp [altitude,latitude_lo h]
private theorem altitude_hi {s : ℝ} (h : 1/32 ≤ s) : altitude s = 1 := by simp [altitude,latitude_hi h]

theorem smooth_stretch : ContDiff ℝ ∞ stretch := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases h : s < 1/64
  · have H : stretch =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds h] with t ht
      simp [stretch, latitude_lo ht.le]
    exact contDiffAt_const.congr_of_eventuallyEq H
  · have hs : 0 < s := by linarith [le_of_not_gt h]
    exact (Real.contDiff_sin.comp smooth_latitude).contDiffAt.div
      (contDiffAt_id.sqrt hs.ne') (Real.sqrt_pos.mpr hs).ne'

theorem identity {s : ℝ} (hs : 0 ≤ s) : s * stretch s^2 + altitude s^2 = 1 := by
  rcases eq_or_lt_of_le hs with rfl | h
  · norm_num [altitude_lo (by norm_num : (0:ℝ) ≤ 1/64)]
  · rw [stretch, altitude, neg_sq, div_pow, Real.sq_sqrt h.le]
    field_simp [h.ne']
    nlinarith [Real.sin_sq_add_cos_sq (latitude s)]

def plane (z : ℂ) : ℂ × ℝ := (stretch (‖z‖^2) • z, altitude (‖z‖^2))

theorem smooth_plane : ContDiff ℝ ∞ plane :=
  ((smooth_stretch.comp (contDiff_norm_sq ℝ)).smul contDiff_id).prodMk
    (smooth_altitude.comp (contDiff_norm_sq ℝ))

theorem plane_unit (z : ℂ) : ‖(plane z).1‖^2 + (plane z).2^2 = 1 := by
  simp only [plane, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [mul_comm]
  exact identity (sq_nonneg _)

theorem plane_outer {z : ℂ} (h : 1/4 ≤ ‖z‖) : plane z = (0,1) := by
  have hs : 1/32 ≤ ‖z‖^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) h]
  simp [plane, stretch, latitude_hi hs, altitude_hi hs]

def density (z : ℂ) := deriv altitude (‖z‖^2)/(2*π)

private theorem smooth_deriv_altitude : ContDiff ℝ ∞ (deriv altitude) :=
  (contDiff_infty_iff_deriv.mp smooth_altitude).2

theorem smooth_density : ContDiff ℝ ∞ density :=
  (smooth_deriv_altitude.comp (contDiff_norm_sq ℝ)).div_const _

theorem density_zero {z : ℂ} (h : 1/4 ≤ ‖z‖) : density z = 0 := by
  have hs : 1/32 < ‖z‖^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) h]
  have he : altitude =ᶠ[𝓝 (‖z‖^2)] fun _ ↦ 1 := by
    filter_upwards [lt_mem_nhds hs] with y hy
    exact altitude_hi hy.le
  simp [density, he.deriv_eq]

theorem compact_density : HasCompactSupport density :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (1/4)) fun _ hz ↦
    density_zero (le_of_lt (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)))

private def primitive (r : ℝ) := altitude (r^2)-1

private theorem compact_primitive : HasCompactSupport primitive := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  have h : 1/32 ≤ x^2 := by
    rcases not_and_or.mp (show ¬(-1 ≤ x ∧ x ≤ 1) from hx) with h | h
    · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ -x)]
    · nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ x)]
  simp [primitive, altitude_hi h]

private theorem primitive_deriv (r : ℝ) : deriv primitive r = deriv altitude (r^2) * (2*r) := by
  have h := ((smooth_altitude.differentiable (by simp) (r^2)).hasDerivAt.comp r
    (hasDerivAt_pow 2 r)).sub_const 1
  change HasDerivAt primitive _ r at h
  simpa using h.deriv

private theorem radial_integral :
    (∫ r in Ioi (0:ℝ), r * (deriv altitude (r^2)/(2*π))) = 1/(2*π) := by
  have he (r : ℝ) : r*(deriv altitude (r^2)/(2*π)) = (4*π)⁻¹ * deriv primitive r := by
    rw [primitive_deriv]
    ring
  have hs : ContDiff ℝ 1 primitive :=
    ((smooth_altitude.comp (contDiff_id.pow 2)).sub contDiff_const).of_le (by simp)
  simp_rw [he]
  rw [integral_const_mul, HasCompactSupport.integral_Ioi_deriv_eq hs compact_primitive]
  simp [primitive, altitude_lo (by norm_num : (0:ℝ) ≤ 1/64)]
  ring

theorem integral_density : ∫ z, density z = 1 := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have he (p : ℝ × ℝ) : p.1 • density (Complex.polarCoord.symm p) =
      (p.1 * (deriv altitude (p.1^2)/(2*π))) * 1 := by
    simp [density]
  simp_rw [he]
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul
    (fun r : ℝ ↦ r * (deriv altitude (r^2)/(2*π))) (fun _ : ℝ ↦ (1:ℝ)), radial_integral]
  simp [Real.volume_real_Ioo_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  ring

def cross (v w : ℂ) := v.re*w.im - v.im*w.re

/-- The ordinary outward area on the unit sphere in complex-horizontal coordinates. -/
def sphereArea (p v w : ℂ × ℝ) :=
  p.2 * cross v.1 w.1 + v.2 * cross w.1 p.1 + w.2 * cross p.1 v.1

private theorem id_all (s : ℝ) : s * stretch s^2 + altitude s^2 = 1 := by
  rcases le_or_gt 0 s with h | h
  · exact identity h
  · have hl : s ≤ 1/64 := by linarith
    simp [stretch, latitude_lo hl, altitude_lo hl]

private theorem deriv_identity (s : ℝ) :
    stretch s^2 + 2*s*stretch s*deriv stretch s + 2*altitude s*deriv altitude s = 0 := by
  have h := ((hasDerivAt_id s).mul ((smooth_stretch.differentiable (by simp) s).hasDerivAt.pow 2)).add
    ((smooth_altitude.differentiable (by simp) s).hasDerivAt.pow 2)
  have he : (fun r : ℝ ↦ r*stretch r^2+altitude r^2) = fun _ ↦ 1 := funext id_all
  change HasDerivAt (fun r : ℝ ↦ r*stretch r^2+altitude r^2) _ s at h
  rw [he] at h
  have hz := h.unique (hasDerivAt_const s 1)
  simp at hz
  linarith

private def linearSq (z : ℂ) := (2*z.re) • Complex.reCLM + (2*z.im) • Complex.imCLM

private theorem hasSq (z : ℂ) : HasFDerivAt (fun u : ℂ ↦ ‖u‖^2) (linearSq z) z := by
  have h := (Complex.reCLM.hasFDerivAt (x := z)).pow 2 |>.add
    ((Complex.imCLM.hasFDerivAt (x := z)).pow 2)
  convert h using 1
  · funext u
    change ‖u‖^2 = u.re^2+u.im^2
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  · ext v
    simp [linearSq]

private theorem plane_tangent (z v : ℂ) :
    fderiv ℝ plane z v =
      (stretch (‖z‖^2) • v + (deriv stretch (‖z‖^2)*(linearSq z v)) • z,
       deriv altitude (‖z‖^2)*(linearSq z v)) := by
  have ha : HasFDerivAt (fun u : ℂ ↦ stretch (‖u‖^2)) ((deriv stretch (‖z‖^2)) • linearSq z) z :=
    (smooth_stretch.differentiable (by simp) (‖z‖^2)).hasDerivAt.comp_hasFDerivAt
      (f := fun u : ℂ ↦ ‖u‖^2) z (hasSq z)
  have hb : HasFDerivAt (fun u : ℂ ↦ altitude (‖u‖^2)) ((deriv altitude (‖z‖^2)) • linearSq z) z :=
    (smooth_altitude.differentiable (by simp) (‖z‖^2)).hasDerivAt.comp_hasFDerivAt
      (f := fun u : ℂ ↦ ‖u‖^2) z (hasSq z)
  have H := (ha.smul (hasFDerivAt_id (𝕜 := ℝ) z)).prodMk hb
  change HasFDerivAt plane _ z at H
  rw [H.fderiv]
  simp [mul_comm]

theorem plane_area (z v w : ℂ) :
    sphereArea (plane z) (fderiv ℝ plane z v) (fderiv ℝ plane z w) / (4*π) =
      -(density z * cross v w) := by
  let s := ‖z‖^2
  have hh : sphereArea (plane z) (fderiv ℝ plane z v) (fderiv ℝ plane z w) =
      (altitude s*(stretch s^2+2*s*stretch s*deriv stretch s) -
        2*s*stretch s^2*deriv altitude s) * cross v w := by
    rw [plane_tangent, plane_tangent]
    simp only [sphereArea, plane, cross, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, linearSq, add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    dsimp [s]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hh]
  have he : altitude s*(stretch s^2+2*s*stretch s*deriv stretch s) -
      2*s*stretch s^2*deriv altitude s = -2*deriv altitude s := by
    linear_combination altitude s * deriv_identity s - 2*deriv altitude s * id_all s
  rw [he, density]
  dsimp only [s]
  ring

theorem stretch_nonneg (s : ℝ) : 0 ≤ stretch s := by
  unfold stretch
  apply div_nonneg _ (Real.sqrt_nonneg _)
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one _)

theorem plane_zero : plane 0 = (0,-1) := by simp [plane, altitude_lo (by norm_num : (0:ℝ) ≤ 1/64)]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIRadial
