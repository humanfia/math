import Submission.Obl.Weinstein__vortexDiskCompactness.Plane

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Set Metric Complex
open scoped ContDiff Topology

noncomputable def frame (e f : ℂ) : ℂ →L[ℝ] ℂ := reCLM.smulRight e + imCLM.smulRight f
theorem frame_one (e f : ℂ) : frame e f 1 = e := by simp [frame]
theorem frame_I (e f : ℂ) : frame e f I = f := by simp [frame]

theorem frame_injective {e f : ℂ} (h : 0 < area e f) : Function.Injective (frame e f) := by
  let G (v : ℂ) : ℂ := ⟨area v f, area e v⟩
  have hid (v : ℂ) : G (frame e f v) = (area e f : ℂ) * v := by
    apply Complex.ext <;> simp [G, frame, area, Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring
  intro x y hxy
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr h.ne') ((hid x).symm.trans ((congrArg G hxy).trans (hid y)))

noncomputable def place (c : ℂ) (L : ℂ →L[ℝ] ℂ) (w : ℂ) : ℂ := c + L w
noncomputable def formPull (c : ℂ) (L : ℂ →L[ℝ] ℂ) (A : ℂ → ℂ →L[ℝ] ℝ) (w : ℂ) :=
  (A (place c L w)).comp L

theorem place_fderiv (c : ℂ) (L : ℂ →L[ℝ] ℂ) (w : ℂ) : HasFDerivAt (place c L) L w :=
  L.hasFDerivAt.const_add c

theorem place_smooth (c : ℂ) (L : ℂ →L[ℝ] ℂ) : ContDiff ℝ ∞ (place c L) :=
  contDiff_const.add L.contDiff

theorem formPull_smooth {c : ℂ} {L : ℂ →L[ℝ] ℂ} {A : ℂ → ℂ →L[ℝ] ℝ} {U V : Set ℂ}
    (h : ContDiffOn ℝ ∞ A U) (hm : MapsTo (place c L) V U) :
    ContDiffOn ℝ ∞ (formPull c L A) V :=
  (((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip L).contDiff.comp_contDiffOn
    (h.comp (place_smooth c L).contDiffOn hm))

theorem pull_cov {c w : ℂ} {L : ℂ →L[ℝ] ℂ} {u : ℂ → ℂ} (A : ℂ → ℂ →L[ℝ] ℝ)
    (hu : DifferentiableAt ℝ u (place c L w)) (v : ℂ) :
    cov (formPull c L A) (u ∘ place c L) w v = cov A u (place c L w) (L v) := by
  dsimp only [cov]
  rw [fderiv_comp w hu (place_fderiv c L w).differentiableAt, (place_fderiv c L w).fderiv]
  rfl

theorem pull_curv {c w : ℂ} {L : ℂ →L[ℝ] ℂ} {A : ℂ → ℂ →L[ℝ] ℝ}
    (hA : DifferentiableAt ℝ A (place c L w)) (v t : ℂ) :
    curv (formPull c L A) w v t = curv A (place c L w) (L v) (L t) := by
  let Q := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip L
  have h : HasFDerivAt (formPull c L A) (Q.comp ((fderiv ℝ A (place c L w)).comp L)) w :=
    Q.hasFDerivAt.comp w (hA.hasFDerivAt.comp w (place_fderiv c L w))
  simp only [curv, h.fderiv]
  rfl

private theorem cr_change_frame (D : ℂ →L[ℝ] ℂ) (e f v w : ℂ) {C K : ℝ}
    (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (hCR : ‖D v + I*D w‖ ≤ K) :
    ‖D e + I*D f‖ ≤ K + C*(‖e-v‖+‖f-w‖) := by
  have heq : D e + I*D f = (D v+I*D w) + D (e-v) + I*D (f-w) := by simp only [map_sub]; ring
  rw [heq]
  calc
    _ ≤ (‖D v+I*D w‖+‖D (e-v)‖) + ‖I*D (f-w)‖ :=
      (norm_add_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ _ := by rw [norm_mul, norm_I, one_mul]; linarith [hD (e-v), hD (f-w)]

/-- In frozen frame coordinates the scaled CR error is bounded by the original
residual divided by the scale and the oscillation of the frame. -/
theorem rescaled_cr {s K : ℝ} (hs : 0 < s) {c z e f v w : ℂ} {A : ℂ → ℂ →L[ℝ] ℝ} {u : ℂ → ℂ}
    : let L := s⁻¹ • frame e f
      let p := place c L z
      DifferentiableAt ℝ u p → (∀ x, ‖cov A u p x‖ ≤ K*s*‖x‖) →
      ‖cov A u p v + I*cov A u p w‖ ≤ K →
    ‖cov (formPull c L A) (u ∘ place c L) z 1 + I*cov (formPull c L A) (u ∘ place c L) z I‖
      ≤ K/s + K*(‖e-v‖+‖f-w‖) := by
  intro L p hu hd hcr
  rw [pull_cov A hu, pull_cov A hu]
  simp only [← covMap_apply]
  let D := covMap A u p
  change ‖D (L 1) + I*D (L I)‖ ≤ _
  simp only [L, smul_apply, frame_one, frame_I, map_smul]
  simp only [Complex.real_smul]
  simp only [Complex.ofReal_inv]
  rw [show (s⁻¹ : ℂ) * D e + I * ((s⁻¹ : ℂ)*D f) = (s⁻¹ : ℂ) * (D e + I*D f) by ring]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h := cr_change_frame D e f v w (C := K*s)
    (by simpa only [D, covMap_apply] using hd) (by simpa only [D, covMap_apply] using hcr)
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)).trans_eq (by field_simp)

theorem rescaled_curv {s K α : ℝ} (hs : 0 < s) {c z e f v w : ℂ} {A : ℂ → ℂ →L[ℝ] ℝ}
    : let L := s⁻¹ • frame e f
      let p := place c L z
      DifferentiableAt ℝ A p → 0 ≤ area e f → curv A p v w - s^2*α ≤ K*s →
    area v w * curv (formPull c L A) z 1 I ≤ area e f * (α + K/s) := by
  intro L p hA ha hcurv
  rw [pull_curv hA, curv_area, show L 1 = s⁻¹ • e by simp [L, frame_one],
    show L I = s⁻¹ • f by simp [L, frame_I]]
  have hdet : area (s⁻¹ • e) (s⁻¹ • f) = s⁻¹^2 * area e f := by
    simp [area, Complex.real_smul, Complex.mul_re, Complex.mul_im]; ring
  rw [hdet, show place c L z = p from rfl]
  rw [curv_area] at hcurv
  have hmul := mul_le_mul_of_nonneg_left (show area v w * curv A p 1 I ≤ s^2*α+K*s by linarith) ha
  field_simp
  nlinarith

end Submission.Obl.Weinstein__vortexDiskCompactness
