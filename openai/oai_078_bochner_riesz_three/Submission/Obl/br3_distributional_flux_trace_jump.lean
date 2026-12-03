import Submission.Obl.br3_distributional_flux_trace_jump.Rescale
import Submission.Obl.br3_distributional_flux_trace_jump.StepTest
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.br3_distributional_flux_trace_jump`

Rescale the distributional inequality at the interior point and use the two strong
half-ball traces to pass to step fields. A nonnegative separable compact test then
computes the normal jump coefficient, with a strictly positive line mass.
-/

open Submission.Obl.br3_distributional_flux_trace_jump in
theorem Submission.br3_distributional_flux_trace_jump : ∀ (W : Set (ℝ × ℝ)) (i u L p : ℝ) (z D : (ℝ × ℝ) → ℝ) (Z d : Fin 2 → ℝ), IsOpen W → (i,u) ∈ W → Measurable z → Measurable D → (∃ M : ℝ, ∀ q, |z q| ≤ M ∧ |D q| ≤ M) → (∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W → (∀ q, 0 ≤ φ q) → (∫ q, z q*(fderiv ℝ φ q) (-L,1)) ≤ (∫ q, D q*(fderiv ℝ φ q) (1,0))) → (∀ k : Fin 2, (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) z i u p (Z k) k ∧ (fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))) D i u p (d k) k) → (L-p)*(Z 1-Z 0) ≤ d 0-d 1 := by
  intro W i u L p z D Z d hW hc hz hD hM hweak htrace
  obtain ⟨M, hM⟩ := hM
  have hineq := step_ineq_of_traces hW hc L p hz hD
    (fun q => (hM q).1) (fun q => (hM q).2) hweak Z d
    (fun k => (htrace k).1) (fun k => (htrace k).2)
    (testFn_contDiff p) (testFn_hasCompactSupport p)
    (tsupport_testFn_subset_ball p) (testFn_nonneg p)
  simp only [stepField] at hineq
  rw [integral_step_fderiv_testFn, integral_step_fderiv_testFn] at hineq
  simp only [mul_one, one_mul, mul_zero, add_zero] at hineq
  have hjump := le_of_mul_le_mul_right hineq (testFnMass_pos p)
  nlinarith
