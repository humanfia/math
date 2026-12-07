import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.DiskNormalization

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

/-- A holomorphic logarithm of the nonvanishing derivative identifies
its derivative with the logarithmic derivative. -/
theorem classS_derivative_log {f : ℂ → ℂ}
    (hf : f ∈ LeanPool.LeanComplexAnalysis.classS) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, exp (L z - L 0) = deriv f z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv L z = deriv (deriv f) z / deriv f z := by
  have hfa : AnalyticOnNhd ℂ f (ball 0 1) :=
    hf.1.differentiableOn.analyticOnNhd isOpen_ball
  have hne : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 :=
    fun z hz => deriv_ne_zero_of_inj isOpen_ball hf.1.differentiableOn hf.2.1 hz
  obtain ⟨L, hL, he⟩ := LeanPool.LeanComplexAnalysis.exists_log_of_analytic_nonzero_on_ball
    (deriv f) hfa.deriv.analyticOn hne
  have hLa : AnalyticOnNhd ℂ L (ball 0 1) :=
    hL.differentiableOn.analyticOnNhd isOpen_ball
  refine ⟨L, hLa, fun z hz => ?_, fun z hz => ?_⟩
  · rw [exp_sub, he z hz, he 0 (mem_ball_self one_pos), hf.2.2.2, div_one]
  · have heq : (fun w => exp (L w)) =ᶠ[𝓝 z] deriv f :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) he
    have hd := ((hLa z hz).differentiableAt.hasDerivAt.cexp).deriv
    rw [heq.deriv_eq, he z hz] at hd
    apply (eq_div_iff (hne z hz)).mpr
    linear_combination -hd

/-- Coarse distortion bound on each smaller closed disk. -/
theorem classS_derivative_growth_bound {f : ℂ → ℂ}
    (hf : f ∈ LeanPool.LeanComplexAnalysis.classS) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖deriv f z‖ ≤ Real.exp (80 * r / (1 - r)) := by
  obtain ⟨L, hL, he, hd⟩ := classS_derivative_log hf
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hbound (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) : ‖deriv L w‖ ≤ 80 / (1 - r) := by
    rw [hd w (hsub hw)]
    apply (classS_logarithmic_deriv_bound hf (hsub hw)).trans
    have hw' : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    apply div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hr1)
    linarith
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hL w (hsub hw)).differentiableAt) hbound (convex_closedBall (0 : ℂ) r)
    (mem_closedBall_self hr) (mem_closedBall_zero_iff.mpr hz)
  simp only [sub_zero] at hdiff
  have hdiff' : ‖L z - L 0‖ ≤ 80 * r / (1 - r) := by
    calc
      _ ≤ (80 / (1 - r)) * ‖z‖ := hdiff
      _ ≤ (80 / (1 - r)) * r := by gcongr
      _ = 80 * r / (1 - r) := by ring
  rw [← he z (hsub (mem_closedBall_zero_iff.mpr hz)), Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hdiff')

/-- A uniform growth bound for the normalized univalent class on every
compact subdisk. -/
theorem classS_growth_bound {f : ℂ → ℂ}
    (hf : f ∈ LeanPool.LeanComplexAnalysis.classS) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ Real.exp (80 * r / (1 - r)) * r := by
  have hfa := hf.1.differentiableOn.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have hbound (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) r) :
      ‖deriv f w‖ ≤ Real.exp (80 * r / (1 - r)) :=
    classS_derivative_growth_bound hf hr hr1 (mem_closedBall_zero_iff.mp hw)
  have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hfa w (hsub hw)).differentiableAt) hbound (convex_closedBall (0 : ℂ) r)
    (mem_closedBall_self hr) (mem_closedBall_zero_iff.mpr hz)
  simp only [hf.2.2.1, sub_zero] at hdiff
  exact hdiff.trans (by gcongr)

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
