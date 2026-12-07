-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIICompression.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIICompression.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIFluxChart

/-! # Realization of the localized meridian form by a sphere self-map -/

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIICompression

open Set Metric Topology Filter TypeIIRadial TypeIIFlux
open scoped ContDiff

noncomputable section

abbrev Z := ℂ × ℝ
def onSphere (p : Z) : Prop := ‖p.1‖^2+p.2^2=1
def north : Z := (0,1)

def compress (p : Z) := north + southWeight p • (plane (stereo p)-north)

theorem smooth_compress : ContDiff ℝ ∞ compress := by
  have hs : ContDiff ℝ ∞ southWeight := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_snd)
  exact contDiff_const.add (hs.smul ((smooth_plane.comp smooth_stereo).sub contDiff_const))

private theorem south_one {p : Z} (h : p.2 ≤ -(1/2)) : southWeight p = 1 :=
  Real.smoothTransition.one_of_one_le (by change 1 ≤ -2*p.2; linarith)

private theorem south_zero {p : Z} (h : 0 ≤ p.2) : southWeight p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by change -2*p.2 ≤ 0; linarith)

private theorem away_south {p : Z} (hp : onSphere p) (ha : -(1/2) ≤ p.2) (hb : p.2 ≤ 0) :
    1/4 ≤ ‖stereo p‖ := by
  have hh : 0 < 1-p.2 := by linarith
  rw [stereo_lower hb,norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), ← div_eq_inv_mul,
    le_div_iff₀ hh]
  have h₁ : p.2^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ p.2+1/2) (by linarith : 0 ≤ 1/2-p.2)]
  have h₂ : 1/2 ≤ ‖p.1‖ := by
    change ‖p.1‖^2+p.2^2=1 at hp
    nlinarith [norm_nonneg p.1]
  linarith

theorem compress_lower {p : Z} (hp : onSphere p) (h : p.2 ≤ 0) : compress p = plane (stereo p) := by
  rcases le_total p.2 (-(1/2)) with ha | ha
  · simp [compress, south_one ha]
  · have he : plane (stereo p) = north := plane_outer (away_south hp ha h)
    simp [compress,he]

theorem compress_upper {p : Z} (hp : onSphere p) (h : -(1/2) ≤ p.2) : compress p = north := by
  rcases le_total p.2 0 with ha | ha
  · exact (compress_lower hp ha).trans (plane_outer (away_south hp h ha))
  · simp [compress, south_zero ha]

theorem compress_unit {p : Z} (hp : onSphere p) : onSphere (compress p) := by
  rcases le_total p.2 0 with h | h
  · rw [compress_lower hp h]; exact plane_unit _
  · rw [compress_upper hp (by linarith)]
    norm_num [north,onSphere]

private theorem sphere_ne_zero {p : Z} (h : onSphere p) : p ≠ 0 := by
  rintro rfl
  norm_num [onSphere] at h

private theorem horizontal {p : Z} (hp : onSphere p) :
    ∃ c : ℝ, 0 ≤ c ∧ (compress p).1 = c • p.1 := by
  rcases le_total p.2 0 with h | h
  · refine ⟨stretch (‖stereo p‖^2)*(1-p.2)⁻¹, mul_nonneg (stretch_nonneg _)
      (inv_nonneg.mpr (by linarith)), ?_⟩
    rw [compress_lower hp h]
    change stretch (‖stereo p‖^2) • stereo p = _
    rw [← smul_smul, ← stereo_lower h]
  · refine ⟨0, le_rfl, ?_⟩
    rw [compress_upper hp (by linarith)]
    simp [north]

/-- Straight interpolation gives a homotopy of nonzero sphere directions. -/
theorem chord_ne {p : Z} (hp : onSphere p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-t) • p + t • compress p ≠ 0 := by
  by_cases he : p.1 = 0
  · have hv : p.2 = 1 ∨ p.2 = -1 := by
      change ‖p.1‖^2+p.2^2=1 at hp
      rw [he] at hp
      norm_num at hp
      exact hp
    have hf : compress p = p := by
      rcases hv with h | h
      · rw [compress_upper hp (by linarith)]
        exact Prod.ext he.symm h.symm
      · rw [compress_lower hp (by linarith), stereo_lower (by linarith), he, smul_zero, plane_zero]
        exact Prod.ext he.symm h.symm
    rw [hf,← add_smul,sub_add_cancel,one_smul]
    exact sphere_ne_zero hp
  · rcases lt_or_eq_of_le ht.2 with h | rfl
    · obtain ⟨c,hc,hq⟩ := horizontal hp
      intro hz
      have H : (1-t) • p.1 + t • (compress p).1 = 0 := congrArg Prod.fst hz
      rw [hq, smul_smul, ← add_smul] at H
      exact he ((smul_eq_zero.mp H).resolve_left ((add_pos_of_pos_of_nonneg (sub_pos.mpr h)
        (mul_nonneg ht.1 hc)).ne'))
    · simpa using (sphere_ne_zero (compress_unit hp))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On every smooth sphere-valued germ the ordinary normalized area of the
compressed direction is the negative of the south-oriented local form. -/
theorem normalized_area {f : X → Z} {x : X} (hf : DifferentiableAt ℝ f x)
    (hs : ∀ᶠ y in 𝓝 x, onSphere (f y)) (v w : X) :
    sphereArea (compress (f x)) (fderiv ℝ (compress ∘ f) x v) (fderiv ℝ (compress ∘ f) x w) /
      (4*Real.pi) = -(weight (f x)*cross (fderiv ℝ (stereo ∘ f) x v) (fderiv ℝ (stereo ∘ f) x w)) := by
  have hp := hs.self_of_nhds
  rcases le_or_gt (f x).2 (-(1/2)) with hh | hh
  · have he : (compress ∘ f) =ᶠ[𝓝 x] plane ∘ stereo ∘ f := by
      filter_upwards [hs, hf.continuousAt.snd.eventually (gt_mem_nhds (show (f x).2 < 0 by linarith))]
        with y hy hyv
      exact compress_lower hy hyv.le
    have hd := (smooth_stereo.differentiable (by simp) _).comp x hf
    rw [compress_lower hp (by linarith), he.fderiv_eq, fderiv_comp x
      (smooth_plane.differentiable (by simp) _) hd]
    change sphereArea (plane _) (fderiv ℝ plane _ _) (fderiv ℝ plane _ _) / _ = _
    rw [weight, south_one hh, one_mul]
    exact plane_area (stereo (f x)) _ _
  · have he : (compress ∘ f) =ᶠ[𝓝 x] fun _ ↦ north := by
      filter_upwards [hs, hf.continuousAt.snd.eventually (lt_mem_nhds hh)] with y hy hyv
      exact compress_upper hy hyv.le
    have hw : weight (f x) = 0 := by
      rcases le_total (f x).2 0 with hl | hl
      · simp [weight, kernel_zero (away_south hp hh.le hl)]
      · simp [weight, south_zero hl]
    rw [he.fderiv_eq, hw]
    simp [sphereArea, cross]

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIICompression
