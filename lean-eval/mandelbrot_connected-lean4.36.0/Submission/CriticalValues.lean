import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Submission.OrbitPolynomial

open Polynomial Set

namespace Submission.CriticalValues

open Helpers OrbitPolynomial

theorem rootSet_orbitPolynomial_succ_subset_mandelbrot (n : ℕ) :
    (orbitPolynomial (n + 1)).rootSet ℂ ⊆
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  intro c hc
  rw [mem_rootSet, coe_aeval_eq_eval] at hc
  exact mem_mandelbrot_of_eval_orbitPolynomial_succ_eq_zero hc.2

/-- Every critical parameter of an orbit polynomial lies in the radius-two
parameter disk. This is the Gauss--Lucas consequence of the fact that every
root is a periodic Mandelbrot parameter. -/
theorem norm_criticalParameter_orbitPolynomial_succ_le_two
    (n : ℕ) (c : ℂ)
    (hc : (orbitPolynomial (n + 1)).derivative.eval c = 0) :
    ‖c‖ ≤ 2 := by
  let p := orbitPolynomial (n + 1)
  have hpdegree : 0 < p.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    simp only [p, natDegree_orbitPolynomial_succ]
    positivity
  have hpderivative : p.derivative ≠ 0 := by
    apply derivative_ne_zero.mpr
    exact (natDegree_pos_iff_degree_pos.mpr hpdegree).ne'
  have hcroot : c ∈ p.derivative.rootSet ℂ := by
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨hpderivative, hc⟩
  have hcconvex : c ∈ convexHull ℝ (p.rootSet ℂ) :=
    rootSet_derivative_subset_convexHull_rootSet hpdegree hcroot
  have hroots :
      p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 2 := by
    simpa only [p] using
      (rootSet_orbitPolynomial_succ_subset_mandelbrot n).trans
        mandelbrot_subset_closedBall
  have hcball : c ∈ Metric.closedBall (0 : ℂ) 2 :=
    convexHull_min hroots (convex_closedBall (0 : ℂ) 2) hcconvex
  simpa [Metric.mem_closedBall, dist_eq_norm] using hcball

end Submission.CriticalValues
