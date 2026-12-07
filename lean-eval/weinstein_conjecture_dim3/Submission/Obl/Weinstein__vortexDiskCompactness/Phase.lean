import Submission.Obl.Weinstein__vortexDiskCompactness.AngularMean
import Submission.Obl.Weinstein__vortexDiskCompactness.Plane
namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff

private theorem localLog_deriv {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (hf : HasDerivAt f d x) (h0 : f x ≠ 0) :
    HasDerivAt (fun y ↦ Complex.log (f y / f x)) (d / f x) x := by
  have hs : f x / f x ∈ slitPlane := by simp [div_self h0]
  simpa [Function.comp_def, div_self h0] using (Complex.hasDerivAt_log hs).comp x (hf.div_const (f x))

theorem logNorm_deriv {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (hf : HasDerivAt f d x) (h0 : f x ≠ 0) :
    HasDerivAt (fun y ↦ Real.log ‖f y‖) (d / f x).re x := by
  have h := (reCLM.hasFDerivAt.comp_hasDerivAt x (localLog_deriv hf h0)).add_const (Real.log ‖f x‖)
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne h0] with y hy
  simp [Complex.log_re, Real.log_div (norm_ne_zero_iff.mpr hy)
    (norm_ne_zero_iff.mpr h0)]

private theorem liftedLog_deriv {f l : ℝ → ℂ} {d : ℂ} {x : ℝ} (hf : HasDerivAt f d x)
    (hl : ContinuousAt l x) (he : ∀ t, exp (l t) = f t) : HasDerivAt l (d / f x) x := by
  have h0 : f x ≠ 0 := he x ▸ exp_ne_zero _
  apply ((localLog_deriv hf h0).add_const (l x)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun y ↦ (l y - l x).im) x := continuous_im.continuousAt.comp (hl.sub continuousAt_const)
  have hn := hc.eventually_mem (show Ioo (-Real.pi) Real.pi ∈ 𝓝 ((l x - l x).im) by
    simp only [sub_self, zero_im]; exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [hn] with y hy
  rw [← he y, ← he x, ← exp_sub, log_exp hy.1 hy.2.le]
  abel

/-- A nonvanishing perturbation on a disk gives a single-valued phase along
any circle where the unperturbed function has norm greater than one half. -/
theorem angle_derivative_mean_zero {R r : ℝ} {u g : ℂ → ℂ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    (hg : ContinuousOn g (ball 0 R)) (hg0 : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hclose : ∀ z ∈ ball 0 R, ‖g z - u z‖ ≤ 1/4)
    (hu : ContDiffOn ℝ ∞ u (ball 0 R))
    (hlo : ∀ t, 1/2 < ‖u (polarPoint r t)‖) :
    angularMean (fun t ↦ (fderiv ℝ u (polarPoint r t) (r • turn t) / u (polarPoint r t)).im) = 0 := by
  let P := polarPoint r
  have hPc : Continuous P := (continuous_const (y := r)).smul ray_cont
  have hmem (t) : P t ∈ ball 0 R := by rw [mem_ball_zero_iff, polar_norm hr]; exact hrR
  let : ContractibleSpace (ball (0 : ℂ) R) := (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hR⟩
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := ball 0 R) (by change SimplyConnectedSpace _; infer_instance) isOpen_ball hg
    (fun ⟨z,hz,he⟩ ↦ hg0 z hz he)
  have huc := hu.continuousOn.comp_continuous hPc hmem
  have hgc := hg.comp_continuous hPc hmem
  let Q (t : ℝ) := g (P t) / u (P t)
  have hune (t) : u (P t) ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans (hlo t))
  have hQc : Continuous Q := hgc.div huc hune
  have hslit (t) : Q t ∈ slitPlane := by
    apply ball_one_subset_slitPlane
    rw [mem_ball, dist_eq_norm]
    change ‖g (P t) / u (P t) - 1‖ < 1
    rw [div_sub_one (hune t), norm_div, div_lt_one (norm_pos_iff.mpr (hune t))]
    linarith [hclose (P t) (hmem t), hlo t]
  let l (t : ℝ) := L (P t) - Complex.log (Q t)
  have hlc : Continuous l := (hLc.comp_continuous hPc hmem).sub
    (continuous_iff_continuousAt.mpr (fun t ↦ (Complex.hasDerivAt_log (hslit t)).continuousAt.comp hQc.continuousAt))
  have hlexp (t) : exp (l t) = u (P t) := by
    have h₁ : exp (L (P t)) = g (P t) := hL (hmem t)
    have h₂ : Q t ≠ 0 := div_ne_zero (hg0 _ (hmem t)) (hune t)
    rw [show l t = _ from rfl, exp_sub, h₁, exp_log h₂]
    dsimp [Q]
    field_simp [hg0 _ (hmem t)]
  let D (t : ℝ) := (fderiv ℝ u (P t) (r • turn t) / u (P t)).im
  have hd (t) : HasDerivAt (fun θ ↦ (l θ).im) (D t) t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (liftedLog_deriv
      (((hu.contDiffAt (isOpen_ball.mem_nhds (hmem t))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (polar_angular r t)) hlc.continuousAt hlexp)
  have hc : Continuous D := continuous_im.comp
    (((hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp_continuous hPc hmem).clm_apply
      ((continuous_const (y := r)).smul turn_cont) |>.div huc hune)
  change angularMean D = 0
  rw [angularMean, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable ..)]
  simp [l, Q, P, (polar_periodic r).eq]

end Submission.Obl.Weinstein__vortexDiskCompactness
