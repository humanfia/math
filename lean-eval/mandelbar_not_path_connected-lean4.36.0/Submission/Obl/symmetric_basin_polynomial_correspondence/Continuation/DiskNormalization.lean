import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.DiskCoefficient
import Submission.LeanPool.RiemannMappingTheorem.DerivInj

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

def diskAffine (a : ℂ) (R : ℝ) (w : ℂ) := a + (R : ℂ) * w

def diskNormalize (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (w : ℂ) :=
  (f (diskAffine a R w) - f a) / ((R : ℂ) * deriv f a)

theorem diskAffine_analyticAt (a : ℂ) (R : ℝ) (w : ℂ) :
    AnalyticAt ℂ (diskAffine a R) w :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

theorem diskAffine_hasDerivAt (a : ℂ) (R : ℝ) (w : ℂ) :
    HasDerivAt (diskAffine a R) (R : ℂ) w := by
  change HasDerivAt (fun z : ℂ => a + (R : ℂ) * z) (R : ℂ) w
  convert ((hasDerivAt_id w).const_mul (R : ℂ)).const_add a using 1 <;> first | rfl | simp only [mul_one]

theorem diskAffine_mapsTo (a : ℂ) {R : ℝ} (hR : 0 < R) :
    MapsTo (diskAffine a R) (ball 0 1) (ball a R) := by
  intro w hw
  rw [mem_ball, dist_eq_norm, diskAffine, add_sub_cancel_left,
    norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hw' : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  nlinarith

theorem diskNormalize_analyticOnNhd {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball a R)) :
    AnalyticOnNhd ℂ (diskNormalize f a R) (ball 0 1) := by
  intro w hw
  exact (((hf _ (diskAffine_mapsTo a hR hw)).comp
    (diskAffine_analyticAt a R w)).sub analyticAt_const).div_const

theorem diskNormalize_mem_classS {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball a R)) (hi : InjOn f (ball a R)) :
    diskNormalize f a R ∈ LeanPool.LeanComplexAnalysis.classS := by
  have hRne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  have hfa : deriv f a ≠ 0 := deriv_ne_zero_of_inj isOpen_ball hf.differentiableOn hi
    (mem_ball_self hR)
  refine ⟨(diskNormalize_analyticOnNhd hR hf).analyticOn, ?_, ?_, ?_⟩
  · intro u hu v hv he
    have hev : f (diskAffine a R u) = f (diskAffine a R v) :=
      sub_left_inj.mp ((div_left_inj' (mul_ne_zero hRne hfa)).mp he)
    have ha := hi (diskAffine_mapsTo a hR hu) (diskAffine_mapsTo a hR hv) hev
    exact mul_left_cancel₀ hRne (add_left_cancel ha)
  · simp [diskNormalize, diskAffine]
  · have hda : DifferentiableAt ℂ f (diskAffine a R 0) := by
      simpa only [diskAffine, mul_zero, add_zero] using (hf a (mem_ball_self hR)).differentiableAt
    have hd := ((hda.hasDerivAt.comp (0 : ℂ) (diskAffine_hasDerivAt a R 0)).sub_const
      (f a)).div_const ((R : ℂ) * deriv f a)
    change HasDerivAt (diskNormalize f a R) _ 0 at hd
    rw [hd.deriv]
    simp only [diskAffine, mul_zero, add_zero]
    field_simp

/-- Affine normalization rescales the logarithmic derivative by the
radius of the source disk. -/
theorem diskNormalize_second_deriv {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : R ≠ 0) (hf : AnalyticAt ℂ f a) (hfa : deriv f a ≠ 0) :
    deriv (deriv (diskNormalize f a R)) 0 =
      (R : ℂ) * (deriv (deriv f) a / deriv f a) := by
  have hfun : deriv (diskNormalize f a R) =
      fun w => deriv (fun w => f (diskAffine a R w)) w / ((R : ℂ) * deriv f a) := by
    funext w
    change deriv (fun w => (f (diskAffine a R w) - f a) /
      ((R : ℂ) * deriv f a)) w = _
    rw [deriv_div_const, deriv_sub_const]
  rw [hfun, deriv_div_const]
  rw [second_deriv_comp (by simpa only [diskAffine, mul_zero, add_zero] using hf)
    (diskAffine_analyticAt a R 0)]
  have had : deriv (diskAffine a R) = fun _ => (R : ℂ) :=
    funext fun w => (diskAffine_hasDerivAt a R w).deriv
  rw [had, deriv_const]
  simp only [diskAffine, mul_zero, add_zero]
  field_simp

/-- A rough logarithmic-derivative estimate on any disk of univalence. -/
theorem univalent_logarithmic_deriv_bound {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball a R)) (hi : InjOn f (ball a R)) :
    ‖deriv (deriv f) a / deriv f a‖ ≤ 80 / R := by
  have hfa := deriv_ne_zero_of_inj isOpen_ball hf.differentiableOn hi (mem_ball_self hR)
  have hb := classS_second_derivative_bound (diskNormalize_mem_classS hR hf hi)
  rw [diskNormalize_second_deriv hR.ne' (hf a (mem_ball_self hR)) hfa, norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_pos hR] at hb
  exact (le_div_iff₀ hR).mpr (by simpa only [mul_comm] using hb)

/-- The centered disk of radius `1 - |z|` stays inside the unit disk. -/
theorem ball_one_sub_norm_subset {z : ℂ} : ball z (1 - ‖z‖) ⊆ ball (0 : ℂ) 1 := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  rw [mem_ball, dist_zero_right]
  have := norm_add_le (w - z) z
  rw [sub_add_cancel] at this
  linarith

theorem classS_logarithmic_deriv_bound {f : ℂ → ℂ}
    (hf : f ∈ LeanPool.LeanComplexAnalysis.classS) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (deriv f) z / deriv f z‖ ≤ 80 / (1 - ‖z‖) := by
  have hz' : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
  exact univalent_logarithmic_deriv_bound (sub_pos.mpr hz')
    ((hf.1.differentiableOn.analyticOnNhd isOpen_ball).mono ball_one_sub_norm_subset)
    (hf.2.1.mono ball_one_sub_norm_subset)

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
