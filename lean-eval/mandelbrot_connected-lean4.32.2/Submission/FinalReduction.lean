import Submission.StageFourRoot
import Submission.Symmetry

namespace Submission.FinalReduction

open Helpers OrbitPolynomial ReciprocalDerivative Transversality
open scoped ComplexConjugate

/-- The explicit critical-value certificates through the fourth orbit
polynomial reduce the exact theorem to terminal-critical escaping prefixes
beginning with the fifth orbit polynomial. -/
theorem mandelbrot_connected_of_nonreal_terminalCritical_from_five
    (hanchor : ∀ c : ℂ, ∀ n j : ℕ,
      c.im ≠ 0 →
      (1 / 4 : ℝ) < ‖c‖ →
      ‖c‖ ≤ 2 →
      4 ≤ n →
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
      orbitDerivative c (n + 1) = 0 →
      ‖orbitDerivative c (j + 1)‖ < 1 →
        False) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply
    ReciprocalDerivative.mandelbrot_connected_of_nonreal_lastSubunitCritical_two
  intro c n j him hquarter hparameter hjtwo hjn hsubunit htail hescape
    hcritical
  by_cases hn : n ≤ 3
  · have hn_cases : n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl
    · have hcone :=
        firstEscapeCone_three c hparameter hescape
      rw [hcritical, mul_zero, norm_zero] at hcone
      exfalso
      linarith [norm_nonneg (orbit c 3)]
    · have hpolycritical :
          (orbitPolynomial 4).derivative.eval c = 0 := by
        simpa only [eval_derivative_orbitPolynomial] using hcritical
      have hbound :=
        StageFourRoot.criticalValue_four_le_two c hpolycritical
      rw [eval_orbitPolynomial] at hbound
      exact False.elim ((not_lt_of_ge hbound) hescape)
  · exact
      le_of_not_gt fun hsmall ↦
        hanchor c n j him hquarter hparameter (by omega) hjtwo hjn
          hsubunit htail hescape hcritical hsmall

/-- The remaining terminal-critical input may equivalently be supplied as a
nonnegative phase estimate at the last subunit orbit point.  The derivative
recurrence puts the same product in the strict left half-plane whenever the
tail estimate is small, so the two signs are incompatible. -/
theorem mandelbrot_connected_of_nonreal_terminalCritical_phase_from_five
    (hphase : ∀ c : ℂ, ∀ n j : ℕ,
      c.im ≠ 0 →
      (1 / 4 : ℝ) < ‖c‖ →
      ‖c‖ ≤ 2 →
      4 ≤ n →
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
      orbitDerivative c (n + 1) = 0 →
        0 ≤ (orbit c j * orbitDerivative c j).re) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_nonreal_terminalCritical_from_five
  intro c n j him hquarter hparameter hn hjtwo hjn hsubunit htail
    hescape hcritical hsmall
  have hnonnegative :=
    hphase c n j him hquarter hparameter hn hjtwo hjn hsubunit htail
      hescape hcritical
  have hnegative :=
    re_orbit_mul_orbitDerivative_neg_of_succ_norm_lt_one hsmall
  exact (not_lt_of_ge hnonnegative) hnegative

/-- Conjugation preserves the terminal-critical last-subunit configuration, so
the remaining phase estimate only has to be proved in the open upper
half-plane. -/
theorem mandelbrot_connected_of_upper_terminalCritical_phase_from_five
    (hphase : ∀ c : ℂ, ∀ n j : ℕ,
      0 < c.im →
      (1 / 4 : ℝ) < ‖c‖ →
      ‖c‖ ≤ 2 →
      4 ≤ n →
      2 ≤ j →
      j ≤ n →
      ‖orbit c j‖ < 1 →
      (∀ k : ℕ, j < k → k ≤ n → 1 ≤ ‖orbit c k‖) →
      2 < ‖orbit c (n + 1)‖ →
      orbitDerivative c (n + 1) = 0 →
        0 ≤ (orbit c j * orbitDerivative c j).re) :
    IsConnected
      LeanEval.ComplexAnalysis.MandelbrotProblem.Mandelbrot := by
  apply mandelbrot_connected_of_nonreal_terminalCritical_phase_from_five
  intro c n j him hquarter hparameter hn hjtwo hjn hsubunit htail
    hescape hcritical
  by_cases hupper : 0 < c.im
  · exact
      hphase c n j hupper hquarter hparameter hn hjtwo hjn hsubunit
        htail hescape hcritical
  · have hlower : c.im < 0 :=
      lt_of_le_of_ne (le_of_not_gt hupper) him
    have hconj_upper : 0 < (conj c).im := by
      rw [Complex.conj_im]
      linarith
    have hconj_tail :
        ∀ k : ℕ, j < k → k ≤ n →
          1 ≤ ‖orbit (conj c) k‖ := by
      intro k hjk hkn
      rw [Symmetry.orbit_conj, Complex.norm_conj]
      exact htail k hjk hkn
    have hconj_critical :
        orbitDerivative (conj c) (n + 1) = 0 := by
      rw [Symmetry.orbitDerivative_conj, hcritical, map_zero]
    have hbound :=
      hphase (conj c) n j hconj_upper
        (by simpa only [Complex.norm_conj] using hquarter)
        (by simpa only [Complex.norm_conj] using hparameter)
        hn hjtwo hjn
        (by
          simpa only [Symmetry.orbit_conj, Complex.norm_conj] using
            hsubunit)
        hconj_tail
        (by
          simpa only [Symmetry.orbit_conj, Complex.norm_conj] using
            hescape)
        hconj_critical
    have hproduct :
        (orbit (conj c) j * orbitDerivative (conj c) j).re =
          (orbit c j * orbitDerivative c j).re := by
      rw [Symmetry.orbit_conj, Symmetry.orbitDerivative_conj,
        ← map_mul, Complex.conj_re]
    rwa [hproduct] at hbound

end Submission.FinalReduction
