import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ExteriorCoefficient

open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

theorem second_deriv_mul {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    deriv (deriv (fun z => f z * g z)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x +
        f x * deriv (deriv g) x := by
  have h := iteratedDeriv_fun_mul (n := 2) hf.contDiffAt hg.contDiffAt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedDeriv_succ, iteratedDeriv_zero] at h
  norm_num at h
  exact h.trans (by ring)

theorem second_deriv_add {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    deriv (deriv (fun z => f z + g z)) x =
      deriv (deriv f) x + deriv (deriv g) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    iteratedDeriv_fun_add (n := 2) hf.contDiffAt hg.contDiffAt

theorem second_deriv_comp {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f (g x)) (hg : AnalyticAt ℂ g x) :
    deriv (deriv (fun z => f (g z))) x =
      deriv (deriv f) (g x) * deriv g x ^ 2 +
        deriv f (g x) * deriv (deriv g) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] using
    iteratedDeriv_comp_two hf.contDiffAt hg.contDiffAt

theorem second_deriv_id_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    deriv (deriv (fun z => z * f z)) 0 = 2 * deriv f 0 := by
  rw [second_deriv_mul (f := fun z : ℂ => z) analyticAt_id hf]
  simp only [deriv_id'', deriv_const, zero_mul, mul_one, zero_add, add_zero]

theorem second_deriv_comp_sq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    deriv (deriv (fun z => f (z ^ 2))) 0 = 2 * deriv f 0 := by
  have h := iteratedDeriv_comp_two (f := fun z : ℂ => z ^ 2) (x := 0)
    (by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hf.contDiffAt)
    ((analyticAt_id.pow 2).contDiffAt)
  simp only [iteratedDeriv_pow, deriv_fun_pow (f := fun z : ℂ => z) differentiableAt_id,
    deriv_id'', zero_pow (by norm_num : 2 ≠ 0)] at h
  norm_num [iteratedDeriv_succ, iteratedDeriv_zero] at h
  exact h.trans (mul_comm _ _)

/-- The derivative of the removable difference quotient is half the
second derivative, proved directly by differentiating its defining product. -/
theorem second_deriv_eq_two_mul_dslope {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) (h0 : f 0 = 0) :
    deriv (deriv f) 0 = 2 * deriv (dslope f 0) 0 := by
  have hu : AnalyticAt ℂ (dslope f 0) 0 :=
    ((LeanPool.LeanComplexAnalysis.analyticOn_dslope_of_analyticOn f hf.analyticOn).differentiableOn.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)
  have he : f = fun z => z * dslope f 0 z := by
    funext z
    simpa only [sub_zero, smul_eq_mul, h0] using (sub_smul_dslope f 0 z).symm
  conv_lhs => rw [he]
  exact second_deriv_id_mul_zero hu

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
