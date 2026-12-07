import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.root_parabolic_basin_boettcher.Exterior
set_option linter.unusedVariables false

/-!
# The normalized Böttcher coordinate on the escaping basin

Convergence of the fifth critical-value subsequence implies a bounded critical
orbit. Reciprocal coordinates turn the escaping basin with infinity adjoined
into a simply connected plane domain. A normalized Riemann map and its
quadratic square-root lift give the conjugacy, and inversion gives the exterior
coordinate with derivative one at infinity.
-/

theorem Submission.root_parabolic_basin_boettcher : ∀ c z : ℂ, (Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z ∧ (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 ∧ deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z)) → ∃ b : OpenPartialHomeomorph ℂ ℂ, (b.source = {w : ℂ | ¬ (∃ M : ℝ, ∀ n : ℕ, ‖Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n w‖ ≤ M)} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧ AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧ (∀ w : ℂ, w ∈ b.source → b (LeanEval.ComplexAnalysis.Tantibar c w) = (starRingEnd ℂ (b w)) ^ 2) ∧ Filter.Tendsto (fun w : ℂ => b w / w) (Filter.cocompact ℂ) (nhds (1 : ℂ))) := by
  intro c z h
  have hc := Submission.Obl.root_parabolic_basin_boettcher.mem_mandelbar_of_fifth_tendsto h.2.2.2.2.2.2
  have hcn : c ≠ 0 := by
    intro he
    apply h.1
    simp [he]
  exact Submission.Obl.root_parabolic_basin_boettcher.exterior_boettcher hc hcn
