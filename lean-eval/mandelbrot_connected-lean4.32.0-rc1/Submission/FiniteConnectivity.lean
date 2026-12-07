import Submission.CriticalValues
import Submission.Lemniscate

open Polynomial

namespace Submission.FiniteConnectivity

open Helpers OrbitPolynomial

theorem isConnected_escapeSet_succ_of_criticalValue_le
    (n : ℕ)
    (hcrit : ∀ c : ℂ,
      (orbitPolynomial (n + 1)).derivative.eval c = 0 →
        ‖(orbitPolynomial (n + 1)).eval c‖ ≤ 2) :
    IsConnected (escapeSet (n + 1)) := by
  rw [escapeSet_eq_polynomial_lemniscate]
  apply Lemniscate.isConnected_lemniscate_of_criticalValue_le
  · norm_num
  · apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_orbitPolynomial_succ]
    positivity
  · exact hcrit

/-- The exact Mandelbrot theorem follows once the orbit-polynomial
transversality estimate puts every finite-stage critical value in the
radius-two disk. -/
theorem mandelbrot_connected_of_criticalValue_le
    (hcrit : ∀ n : ℕ, ∀ c : ℂ,
      (orbitPolynomial (n + 1)).derivative.eval c = 0 →
        ‖(orbitPolynomial (n + 1)).eval c‖ ≤ 2) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply Submission.Approximation.mandelbrot_connected_of_escapeSet_connected
  intro n
  exact isConnected_escapeSet_succ_of_criticalValue_le n (hcrit n)

end Submission.FiniteConnectivity
