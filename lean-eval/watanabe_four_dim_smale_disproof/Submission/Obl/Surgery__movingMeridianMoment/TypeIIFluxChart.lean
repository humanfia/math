-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIFluxChart.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIFluxChart.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIRadial

/-!
# A normalized area form on the two sheets of the type-II center surface

The sphere coordinate forgets the integer deck translation on each sheet.
A neighborhood of the south pole has coordinate z/(1−h). The cutoff makes
the coordinate smooth on all of the ambient three-space, so derivatives
can be taken before restriction to any parameter manifold.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux

open Set Metric Filter Topology MeasureTheory TypeIISurface
open scoped ContDiff ComplexConjugate

noncomputable section

def leaf (v : ℂ) : ℂ × ℝ := (horiz v, height v)

def sphereCoord (w : ℂ) : ℂ × ℝ :=
  (horiz (left w) + horiz (right w), (cover w).2)

theorem smooth_sphereCoord : ContDiff ℝ ∞ sphereCoord :=
  ((smooth_horiz.comp smooth_left).add (smooth_horiz.comp smooth_right)).prodMk smooth_cover.snd

theorem sphere_left {w : ℂ} (h : ‖left w‖ ≤ 1) : sphereCoord w = leaf (left w) := by
  have hr := north (z := right w) (by rw [norm_right]; linarith [separation w])
  simp [sphereCoord, cover_left h, hr.1, leaf]

theorem sphere_right {w : ℂ} (h : ‖right w‖ ≤ 1) : sphereCoord w = leaf (right w) := by
  rw [norm_right] at h
  have hl := north (z := left w) (by linarith [separation w])
  simp [sphereCoord, cover_right h, hl.1, leaf]

theorem sphere_else {w : ℂ} (hl : 1 ≤ ‖left w‖) (hr : 1 ≤ ‖right w‖) :
    sphereCoord w = (0,1) := by
  have he := cover_else hl ((norm_right w) ▸ hr)
  simp [sphereCoord, he, (north hl).1, (north hr).1]

theorem sphere_norm (w : ℂ) : ‖(sphereCoord w).1‖^2 + (sphereCoord w).2^2 = 1 := by
  rcases le_total (‖left w‖) 1 with hl | hl
  · rw [sphere_left hl]; exact on_sphere _
  rcases le_total (‖right w‖) 1 with hr | hr
  · rw [sphere_right hr]; exact on_sphere _
  · simp [sphere_else hl hr]

private def bottomDenom (h : ℝ) := (1-h)^2 + Real.smoothTransition (2*h)

private theorem bottomDenom_pos (h : ℝ) : 0 < bottomDenom h := by
  by_cases hh : h = 1
  · norm_num [bottomDenom, hh, Real.smoothTransition.one_of_one_le (show (1:ℝ) ≤ 2 by norm_num)]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hh)))
      (Real.smoothTransition.nonneg _)

def stereo (p : ℂ × ℝ) : ℂ := ((1-p.2)/bottomDenom p.2) • p.1

theorem stereo_lower {p : ℂ × ℝ} (h : p.2 ≤ 0) : stereo p = (1-p.2)⁻¹ • p.1 := by
  unfold stereo bottomDenom
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  congr 1
  field_simp [show 1-p.2 ≠ 0 by linarith]

theorem smooth_stereo : ContDiff ℝ ∞ stereo := by
  have h : ContDiff ℝ ∞ bottomDenom :=
    ((contDiff_const.sub contDiff_id).pow 2).add
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  exact ((contDiff_const.sub contDiff_snd).div (h.comp contDiff_snd)
    (fun p ↦ (bottomDenom_pos p.2).ne')).smul contDiff_fst

def southWeight (p : ℂ × ℝ) : ℝ := Real.smoothTransition (-2*p.2)

private theorem stereo_leaf {v : ℂ} (h : height v ≤ 0) :
    stereo (leaf v) = (bump v)⁻¹ • v := by
  have hd := (denom_pos v).ne'
  have hp : 0 < bump v := by
    by_contra! hb
    have hb0 := le_antisymm hb bump.nonneg
    have hv : v ≠ 0 := by
      intro h0
      subst v
      have := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
        (show ‖(0:ℂ)‖ ≤ bump.rIn by simp [bump]))
      linarith
    have hs : 0 < height v := by
      unfold height
      rw [hb0]
      exact div_pos (by simpa using sq_pos_of_pos (norm_pos_iff.mpr hv)) (denom_pos v)
    linarith
  rw [stereo_lower (p := leaf v) h]
  change (1-height v)⁻¹ • (scale v • v) = _
  rw [smul_smul]
  congr 1
  have he : 1-height v = 2 * (bump v)^2 / denom v := by
    unfold height
    field_simp [hd]
    unfold denom
    ring
  rw [he, scale]
  field_simp [hd, hp.ne']

private theorem bump_one {v : ℂ} (h : ‖v‖ < 1/3) : bump v = 1 :=
  bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by change ‖v‖ ≤ 1/2; linarith))

private theorem low_height {v : ℂ} (h : ‖v‖ < 1/3) : height v ≤ -(1/2 : ℝ) := by
  apply (div_le_iff₀ (denom_pos v)).mpr
  rw [bump_one h, denom, bump_one h]
  nlinarith [norm_nonneg v, mul_self_lt_mul_self (norm_nonneg v) h]

theorem stereo_leaf_small {v : ℂ} (h : ‖v‖ < 1/3) : stereo (leaf v) = v := by
  rw [stereo_leaf (by linarith [low_height h] : height v ≤ 0), bump_one h]
  simp

/-- The planar density of an explicit degree-one compression of the sphere. -/
def kernel := TypeIIRadial.density

theorem kernel_smooth : ContDiff ℝ ∞ kernel := TypeIIRadial.smooth_density
theorem kernel_compact : HasCompactSupport kernel := TypeIIRadial.compact_density
theorem kernel_integral : ∫ v, kernel v = 1 := TypeIIRadial.integral_density

theorem kernel_zero {v : ℂ} (h : 1/4 ≤ ‖v‖) : kernel v = 0 := TypeIIRadial.density_zero h

def weight (p : ℂ × ℝ) : ℝ := southWeight p * kernel (stereo p)

theorem weight_leaf_small {v : ℂ} (h : ‖v‖ < 1/3) : weight (leaf v) = kernel v := by
  have h1 : southWeight (leaf v) = 1 :=
    Real.smoothTransition.one_of_one_le (by change 1 ≤ -2*height v; linarith [low_height h])
  rw [weight, h1, one_mul, stereo_leaf_small h]

theorem weight_leaf_large {v : ℂ} (h : 1/4 ≤ ‖v‖) : weight (leaf v) = 0 := by
  rcases le_total 0 (height v) with hv | hv
  · have h0 : southWeight (leaf v) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by change -2*height v ≤ 0; linarith)
    simp [weight, h0]
  · have hn : ‖v‖ ≤ ‖stereo (leaf v)‖ := by
      have hp : 0 < bump v := by
        have hb : bump v ≠ 0 := by
          intro he
          have hpos : 0 < height v := by
            apply div_pos _ (denom_pos v)
            rw [he]
            nlinarith [norm_nonneg v]
          linarith
        exact lt_of_le_of_ne bump.nonneg (Ne.symm hb)
      rw [stereo_leaf hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hp).mpr bump.le_one)
    simp [weight, kernel_zero (h.trans hn)]

theorem weight_north (z : ℂ) : weight (z,1) = 0 := by
  have h : southWeight (z,1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [weight, h]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIFlux
