import Submission.Port.RealIrreducible
import Mathlib

/-!
# Normalization of a quadratic preparation

The value and first derivative of the prepared reciprocal unit determine the
coefficients of the approximate Fatou coordinate.
-/

open Filter Topology

namespace Submission.Obl.transit_gate_passage

private theorem iteratedDeriv_square_sub (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ => (w - z) ^ 2) z = if n = 2 then 2 else 0 := by
  change iteratedDeriv n (fun w : ℂ => (fun x : ℂ => x ^ 2) (w + -z)) z = _
  rw [iteratedDeriv_comp_add_const n (fun x : ℂ => x ^ 2) (-z)]
  simp only [add_neg_cancel, iteratedDeriv_fun_pow_zero]
  norm_num

/-- The first two coefficients of the analytic unit at a double zero. -/
theorem quadratic_unit_derivatives {F U : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hU : AnalyticAt ℂ U z)
    (hfac : (fun w => F w - w) =ᶠ[𝓝 z] (fun w => U w * (w - z) ^ 2)) :
    deriv (deriv F) z = 2 * U z ∧
      deriv (deriv (deriv F)) z = 6 * deriv U z := by
  have hprod (n : ℕ) := iteratedDeriv_fun_mul (n := n) hU.contDiffAt
    (show ContDiffAt ℂ n (fun w : ℂ => (w - z) ^ 2) z by fun_prop)
  constructor
  · calc
      deriv (deriv F) z = iteratedDeriv 2 (fun w => F w - w) z := by
        rw [iteratedDeriv_fun_sub hF.contDiffAt (by fun_prop), iteratedDeriv_fun_id]
        simp [iteratedDeriv_succ, iteratedDeriv_zero]
      _ = iteratedDeriv 2 (fun w => U w * (w - z) ^ 2) z := hfac.iteratedDeriv_eq 2
      _ = 2 * U z := by
        rw [hprod]
        norm_num [Finset.sum_range_succ, iteratedDeriv_square_sub, iteratedDeriv_zero]
        ring
  · calc
      deriv (deriv (deriv F)) z = iteratedDeriv 3 (fun w => F w - w) z := by
        rw [iteratedDeriv_fun_sub hF.contDiffAt (by fun_prop), iteratedDeriv_fun_id]
        simp [iteratedDeriv_succ, iteratedDeriv_zero]
      _ = iteratedDeriv 3 (fun w => U w * (w - z) ^ 2) z := hfac.iteratedDeriv_eq 3
      _ = 6 * deriv U z := by
        rw [hprod]
        norm_num [Finset.sum_range_succ, iteratedDeriv_square_sub, iteratedDeriv_one]
        ring

/-- The reciprocal-unit derivative is `β - 1` in the prescribed Fatou normalization. -/
theorem quadratic_unit_normalization {F U : ℂ → ℂ} {z q β : ℂ}
    (hF : AnalyticAt ℂ F z) (hU : AnalyticAt ℂ U z) (hU0 : U z ≠ 0)
    (hfac : (fun w => F w - w) =ᶠ[𝓝 z] (fun w => U w * (w - z) ^ 2))
    (hq : q = deriv (deriv F) z / 2)
    (hβ : β = 1 - deriv (deriv (deriv F)) z / (6 * q ^ 2)) :
    U z = q ∧ 1 + deriv (fun w => (U w)⁻¹) z = β := by
  obtain ⟨h₂, h₃⟩ := quadratic_unit_derivatives hF hU hfac
  have hq' : U z = q := by rw [hq, h₂]; ring
  refine ⟨hq', ?_⟩
  change 1 + deriv (U⁻¹) z = β
  rw [(hU.differentiableAt.hasDerivAt.inv hU0).deriv, hβ, h₃, ← hq']
  ring

end Submission.Obl.transit_gate_passage
