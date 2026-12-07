import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Secants
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.TriangularTurning

open Set MeasureTheory
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- Odd turning is preserved when the tangent of an embedded plane curve is
written in a smooth positive triangular coframe. -/
theorem plane_curve_coframe_turning_odd {c : ℝ → ℝ × ℝ} {g : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g)
    (hcp : Function.Periodic c (2 * Real.pi)) (hgp : Function.Periodic g (2 * Real.pi))
    (hreg : ∀ t, deriv c t ≠ 0)
    (hchord : ∀ t ε, ε ∈ Ioc (0 : ℝ) Real.pi → c (t + ε) ≠ c t)
    (htri : ∀ t, ∃ A B C : ℝ, 0 < A ∧ 0 < C ∧
      g t = ((A * (deriv c t).1 + B * (deriv c t).2 : ℝ) : ℂ) +
        (C * (deriv c t).2 : ℝ) * Complex.I) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..(2 * Real.pi), deriv g t / g t) =
      ((2 * n + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  let f : ℝ → ℂ := fun t => e (c t)
  let f' : ℝ → ℂ := fun t => e (deriv c t)
  let f'' : ℝ → ℂ := fun t => e (deriv (deriv c) t)
  have hc' : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.mp hc).2
  have hc'' : ContDiff ℝ ∞ (deriv (deriv c)) := (contDiff_infty_iff_deriv.mp hc').2
  have hd (t : ℝ) : HasDerivAt f (f' t) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by simp)) t).hasDerivAt
  have hd' (t : ℝ) : HasDerivAt f' (f'' t) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hc'.differentiable (by simp)) t).hasDerivAt
  have hf' : Continuous f' := e.continuous.comp hc'.continuous
  have hf'' : Continuous f'' := e.continuous.comp hc''.continuous
  have hfp : Function.Periodic f (2 * Real.pi) := fun t => congrArg e (hcp t)
  have hfr (t : ℝ) : f' t ≠ 0 := by
    intro h
    exact hreg t (e.injective (h.trans (map_zero e).symm))
  have hfc (t ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) Real.pi) : f (t + ε) ≠ f t :=
    fun h => hchord t ε hε (e.injective h)
  obtain ⟨n, hn⟩ := tangent_turning_integral_odd hd hd' hf' hf'' hfp hfr hfc
  have hdg (t : ℝ) : HasDerivAt g (deriv g t) t := ((hg.differentiable (by simp)) t).hasDerivAt
  have he := integral_logDerivative_triangular hd' hdg hf'' (hg.continuous_deriv (by simp))
    (show f' (2 * Real.pi) = f' 0 by simpa using periodic_derivative hd hfp 0)
    (show g (2 * Real.pi) = g 0 by simpa using hgp 0) hfr
    (by
      intro t
      obtain ⟨A, B, C, hA, hC, h⟩ := htri t
      refine ⟨A, B, C, hA, hC, ?_⟩
      simpa [f', e, Complex.equivRealProdCLM_symm_apply] using h)
  exact ⟨n, he.symm.trans hn⟩

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
