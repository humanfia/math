import Submission.Obl.Weinstein__vortexDiskCompactness.Flux
import Submission.Obl.Weinstein__vortexDiskCompactness.Phase

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Set Metric Real Complex MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate

private theorem radial_cr_bound {A : ℂ → ℂ →L[ℝ] ℝ} {u : ℂ → ℂ} {p : ℂ} {η : ℝ}
    (hlo : 1/2 < ‖u p‖) (hcr : ‖cov A u p 1 + I*cov A u p I‖ ≤ η) (t : ℝ) :
    (fderiv ℝ u p (ray t) / u p).re ≤
      (fderiv ℝ u p (turn t) / u p).im + A p (turn t) + 2*η := by
  let D := covMap A u p
  have h0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans hlo)
  have hη : 0 ≤ η := (norm_nonneg _).trans hcr
  have he : ‖(D (ray t) + I*D (turn t)) / u p‖ ≤ 2*η := by
    rw [turn, rotating_cr, norm_div, norm_mul, norm_conj, ray_norm, one_mul]
    rw [div_le_iff₀ (norm_pos_iff.mpr h0)]
    simp only [D, covMap_apply]
    exact hcr.trans (by nlinarith [mul_le_mul_of_nonneg_right hlo.le hη])
  have hre := (Complex.re_le_norm _).trans he
  have hid (v) : D v / u p = fderiv ℝ u p v / u p + I * ↑(A p v) := by
    rw [show D v = _ from covMap_apply A u p v, cov, add_div, mul_div_cancel_right₀ _ h0]
  rw [add_div, mul_div_assoc, hid, hid] at hre
  simp only [Complex.add_re, Complex.I_mul_re, Complex.I_mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero] at hre
  linarith

/-- If the perturbation has no zero, a negative curvature flux forces a drop in
the mean log modulus proportional to the logarithmic width of a high-modulus annulus. -/
theorem annulus_log_bound {a b R η m : ℝ} {A : ℂ → ℂ →L[ℝ] ℝ} {u g : ℂ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < R)
    (hu : ContDiffOn ℝ ∞ u (ball 0 R)) (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hg : ContinuousOn g (ball 0 R)) (hg0 : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hclose : ∀ z ∈ ball 0 R, ‖g z - u z‖ ≤ 1/4)
    (hlo : ∀ z : ℂ, ‖z‖ ∈ Icc a b → 1/2 < ‖u z‖)
    (hhi : ∀ z ∈ ball 0 R, ‖u z‖ ≤ 2)
    (hcr : ∀ z ∈ ball 0 R, ‖cov A u z 1 + I*cov A u z I‖ ≤ η)
    (hcir : ∀ r ∈ Icc a b, circulation A r + 2*η*r ≤ -m) :
    m * Real.log (b/a) ≤ Real.log 2 - Real.log (1/2) := by
  let P := polarPoint
  let F (r t : ℝ) := Real.log ‖u (P r t)‖
  let D (r t : ℝ) := (fderiv ℝ u (P r t) (ray t) / u (P r t)).re
  let E (r t : ℝ) := (fderiv ℝ u (P r t) (r • turn t) / u (P r t)).im
  let W (r t : ℝ) := A (P r t) (r • turn t)
  have hR := (ha.trans_le hab).trans hb
  have hmem := polar_mem ha.le hb
  have hl (r) (hr : r ∈ Icc a b) (t) : 1/2 < ‖u (P r t)‖ :=
    hlo _ (by rwa [polar_norm (ha.le.trans hr.1)])
  have hne (r) (hr : r ∈ Icc a b) (t) : u (P r t) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans (hl r hr t))
  have hPc (r) : Continuous (P r) := (continuous_const (y := r)).smul ray_cont
  have huc (r) (hr : r ∈ Icc a b) := hu.continuousOn.comp_continuous (hPc r) (hmem r hr)
  have hFc (r) (hr : r ∈ Icc a b) : Continuous (F r) :=
    (huc r hr).norm.log fun t ↦ norm_ne_zero_iff.mpr (hne r hr t)
  have hmaps : MapsTo P.uncurry (Icc a b ×ˢ univ) (ball 0 R) := fun x hx ↦ hmem _ hx.1 _
  have hD : ContinuousOn D.uncurry (Icc a b ×ˢ univ) := continuous_re.comp_continuousOn
    (((hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp polar_cont.continuousOn hmaps).clm_apply
      (ray_cont.comp continuous_snd).continuousOn |>.div (hu.continuousOn.comp polar_cont.continuousOn hmaps)
      (fun x hx ↦ hne x.1 hx.1 x.2))
  have hdr (r) (hr : r ∈ Icc a b) (t) : HasDerivAt (F · t) (D r t) r :=
    logNorm_deriv (((hu.contDiffAt (isOpen_ball.mem_nhds (hmem r hr t))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r (polar_radial r t)) (hne r hr t)
  have hbd (r) (hr : r ∈ Icc a b) : angularMean (D r) ≤ (-m)*r⁻¹ := by
    have hr0 := ha.trans_le hr.1
    have hDc : Continuous (D r) := by
      have hpair : Continuous (fun t : ℝ ↦ (r, t)) := continuous_const.prodMk continuous_id
      exact hD.comp_continuous (f := fun t : ℝ ↦ (r,t)) hpair (fun _ ↦ ⟨hr, trivial⟩)
    have hEc : Continuous (E r) := continuous_im.comp
      (((hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp_continuous (hPc r) (hmem r hr)).clm_apply
        ((continuous_const (y := r)).smul turn_cont) |>.div (huc r hr) (hne r hr))
    have hWc : Continuous (W r) := (hA.continuousOn.comp_continuous (hPc r) (hmem r hr)).clm_apply
      ((continuous_const (y := r)).smul turn_cont)
    have hle (t : ℝ) : r * D r t ≤ E r t + W r t + 2*η*r := by
      have h := mul_le_mul_of_nonneg_left (radial_cr_bound (hl r hr t) (hcr _ (hmem r hr t)) t) hr0.le
      have hej : E r t = r * (fderiv ℝ u (P r t) (turn t) / u (P r t)).im := by
        dsimp only [E]
        rw [map_smul, Complex.real_smul, mul_div_assoc]
        simp [Complex.mul_im]
      rw [hej]
      dsimp only [D, W]
      rw [map_smul, smul_eq_mul]; linarith
    have hmean := angularMean_mono (f := fun t ↦ r * D r t)
      (g := fun t ↦ E r t + W r t + 2*η*r) (continuous_const.mul hDc)
      ((hEc.add hWc).add continuous_const) hle
    rw [angularMean_mul, angularMean_add (f := fun t ↦ E r t + W r t) (hEc.add hWc) (continuous_const (y := 2*η*r)),
      angularMean_add hEc hWc, angularMean_const] at hmean
    have hzero : angularMean (E r) = 0 :=
      angle_derivative_mean_zero hR hr0.le (hr.2.trans_lt hb) hg hg0 hclose hu (hl r hr)
    rw [hzero, zero_add] at hmean
    rw [← div_eq_mul_inv, le_div_iff₀ hr0, mul_comm]
    exact hmean.trans (hcir r hr)
  have hBi : IntervalIntegrable (fun r : ℝ ↦ (-m)*r⁻¹) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.mul (continuousOn_id.inv₀
      (fun x hx ↦ (ha.trans_le hx.1).ne')))
  have h := angularMean_comparison hab (hFc a ⟨le_rfl, hab⟩) (hFc b ⟨hab, le_rfl⟩) hD hdr hBi hbd
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)] at h
  have hlb := angularMean_mono (continuous_const (y := Real.log (1/2))) (hFc b ⟨hab, le_rfl⟩)
    (fun t ↦ Real.log_le_log (by norm_num) (hl b ⟨hab, le_rfl⟩ t).le)
  have hua := angularMean_mono (hFc a ⟨le_rfl, hab⟩) (continuous_const (y := Real.log 2))
    (fun t ↦ Real.log_le_log (norm_pos_iff.mpr (hne a ⟨le_rfl, hab⟩ t)) (hhi _ (hmem a ⟨le_rfl, hab⟩ t)))
  rw [angularMean_const] at hlb hua
  linarith

/-- The negative curvature in the core dominates both the positive curvature
and the residual in the radial CR estimate on the larger, fixed disk. -/
theorem flux_from_core {A : ℂ → ℂ →L[ℝ] ℝ} {q ρ R k η m : ℝ}
    (hq : 0 ≤ q) (hqr : q ≤ ρ) (hr : ρ < R) (hη : 0 ≤ η)
    (hcore : 2*m ≤ k*q^2/2) (hsmall : η*(R^2+2*R) ≤ m)
    (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hF : ∀ z ∈ ball 0 R, curv A z 1 I ≤ η)
    (hFq : ∀ z ∈ ball 0 R, ‖z‖ ≤ q → curv A z 1 I ≤ -k) :
    circulation A ρ + 2*η*ρ ≤ -m := by
  have h₁ := circulation_sub_le (k := -k) (a := 0) le_rfl hq (hqr.trans_lt hr) hA
    (fun z hz ↦ hFq z (mem_ball_zero_iff.mpr ((hz.2.trans hqr).trans_lt hr)) hz.2)
  have h₂ := circulation_sub_le hq hqr hr hA
    (fun z hz ↦ hF z (mem_ball_zero_iff.mpr (hz.2.trans_lt hr)))
  rw [circulation_zero] at h₁
  have hcost : η*((ρ^2-q^2)/2+2*ρ) ≤ η*(R^2+2*R) := by
    apply mul_le_mul_of_nonneg_left _ hη
    nlinarith [sq_le_sq' (by linarith : -R ≤ ρ) hr.le, sq_nonneg ρ, sq_nonneg q]
  linarith

end Submission.Obl.Weinstein__vortexDiskCompactness
