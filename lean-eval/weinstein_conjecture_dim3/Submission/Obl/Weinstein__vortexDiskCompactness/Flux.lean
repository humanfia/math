import Submission.Obl.Weinstein__vortexDiskCompactness.AngularMean
import Submission.Obl.Weinstein__vortexDiskCompactness.Plane

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Real Set MeasureTheory Metric Filter Complex
open scoped Topology ContDiff

/-- Circulation divided by the angle of a full turn. -/
noncomputable def circulation (A : ℂ → ℂ →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  angularMean (fun t ↦ A (polarPoint r t) (r • turn t))

theorem circulation_zero (A : ℂ → ℂ →L[ℝ] ℝ) : circulation A 0 = 0 := by
  simp [circulation, angularMean]

/-- Polar Stokes inequality on an annulus, including a disk when the inner radius is zero. -/
theorem circulation_sub_le {A : ℂ → ℂ →L[ℝ] ℝ} {a b R k : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < R) (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hF : ∀ z : ℂ, ‖z‖ ∈ Icc a b → curv A z 1 I ≤ k) :
    circulation A b - circulation A a ≤ k * (b^2-a^2) / 2 := by
  let P := polarPoint
  let U := ray
  let V := turn
  let H := fderiv ℝ A
  let W (r t : ℝ) := A (P r t) (r • V t)
  let D (r t : ℝ) := H (P r t) (U t) (r • V t) + A (P r t) (V t)
  let E (r t : ℝ) := H (P r t) (r • V t) (U t) + A (P r t) (V t)
  have hmem := polar_mem ha hb
  have hdiff {r} (hr : r ∈ Icc a b) (t) :=
    (hA.contDiffAt (isOpen_ball.mem_nhds (hmem r hr t))).differentiableAt (by simp)
  have hcA := hA.continuousOn
  have hcH := hA.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hPc (r : ℝ) : Continuous (P r) := (continuous_const (y := r)).smul ray_cont
  have hAc (r) (hr : r ∈ Icc a b) : Continuous (fun t ↦ A (P r t)) :=
    hcA.comp_continuous (hPc r) (hmem r hr)
  have hHc (r) (hr : r ∈ Icc a b) : Continuous (fun t ↦ H (P r t)) :=
    hcH.comp_continuous (hPc r) (hmem r hr)
  have hW (r) (hr : r ∈ Icc a b) : Continuous (W r) :=
    (hAc r hr).clm_apply ((continuous_const (y := r)).smul turn_cont)
  have hD (r) (hr : r ∈ Icc a b) : Continuous (D r) :=
    (((hHc r hr).clm_apply ray_cont).clm_apply ((continuous_const (y := r)).smul turn_cont)).add
      ((hAc r hr).clm_apply turn_cont)
  have hE (r) (hr : r ∈ Icc a b) : Continuous (E r) :=
    (((hHc r hr).clm_apply ((continuous_const (y := r)).smul turn_cont)).clm_apply ray_cont).add
      ((hAc r hr).clm_apply turn_cont)
  have hE0 (r) (hr : r ∈ Icc a b) : angularMean (E r) = 0 := by
    have hder (t : ℝ) : HasDerivAt (fun θ ↦ A (P r θ) (U θ)) (E r t) t :=
      ((hdiff hr t).hasFDerivAt.comp_hasDerivAt _ (polar_angular r t)).clm_apply (ray_deriv t)
    rw [angularMean, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
      ((hE r hr).intervalIntegrable ..)]
    change (A (polarPoint r _) (ray _) - A (polarPoint r 0) (ray 0)) / _ = _
    rw [(polar_periodic r).eq, show ray (2*π) = ray 0 from (periodic_circleMap 0 1).eq]
    simp
  have hbd (r) (hr : r ∈ Icc a b) : angularMean (D r) ≤ k*r := by
    have h := angularMean_mono (hD r hr) ((hE r hr).add (continuous_const (y := k*r)))
      (fun t ↦ show D r t ≤ E r t + k*r by
        have he : D r t - E r t = r * curv A (P r t) (U t) (V t) := by
          simp only [D, E, curv, H, map_smul, smul_apply, smul_eq_mul]; ring
        rw [curv_area, show area (U t) (V t) = ‖ray t‖^2 from area_quarter_turn _, ray_norm, one_pow, one_mul] at he
        have hf := hF (P r t) (by rwa [polar_norm (ha.trans hr.1)])
        linarith [mul_le_mul_of_nonneg_left hf (ha.trans hr.1)])
    change angularMean (D r) ≤ angularMean (fun t ↦ E r t + k*r) at h
    rwa [angularMean_add (hE r hr) (continuous_const (y := k*r)), hE0 r hr, angularMean_const, zero_add] at h
  have hcD : ContinuousOn D.uncurry (Icc a b ×ˢ univ) := by
    have hmaps : MapsTo P.uncurry (Icc a b ×ˢ univ) (ball 0 R) := fun x hx ↦ hmem _ hx.1 _
    exact (((hcH.comp polar_cont.continuousOn hmaps).clm_apply
      (ray_cont.comp continuous_snd).continuousOn).clm_apply
      (continuous_fst.smul (turn_cont.comp continuous_snd)).continuousOn).add
      ((hcA.comp polar_cont.continuousOn hmaps).clm_apply (turn_cont.comp continuous_snd).continuousOn)
  have hdr (r) (hr : r ∈ Icc a b) (t) : HasDerivAt (W · t) (D r t) r := by
    have hP : HasDerivAt (fun q ↦ A (P q t)) (H (P r t) (U t)) r :=
      (hdiff hr t).hasFDerivAt.comp_hasDerivAt r (polar_radial r t)
    have hV : HasDerivAt (fun q : ℝ ↦ q • V t) (V t) r := by
      simpa using (hasDerivAt_id r).smul_const (V t)
    exact hP.clm_apply hV
  have h := angularMean_comparison hab (hW a ⟨le_rfl, hab⟩) (hW b ⟨hab, le_rfl⟩) hcD hdr
    ((continuous_const.mul continuous_id).intervalIntegrable ..) hbd
  change _ ≤ ∫ r in a..b, k*r at h
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  exact h.trans_eq (by ring)

end Submission.Obl.Weinstein__vortexDiskCompactness
