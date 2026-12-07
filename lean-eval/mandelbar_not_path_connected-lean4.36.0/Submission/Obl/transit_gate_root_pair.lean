import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.transit_gate_root_pair.Main
set_option linter.unusedVariables false

/-!
# `Submission.transit_gate_root_pair`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.transit_gate_root_pair`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/transit_gate_root_pair/`
belong to this obligation.
-/

theorem Submission.transit_gate_root_pair : ∀ (c z : ℂ), Complex.im (c ^ 3) ≠ 0 → Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (z) ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → ∃ r₀ B₀ : ℝ, 0 < r₀ ∧ 0 < B₀ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℂ, dist a c < δ → (∀ v : ℂ, dist v z < ρ → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 v ≠ v) → ∃ s t : ℂ, dist s z < min ρ r₀ ∧ dist t z < min ρ r₀ ∧ s ≠ t ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 s = t ∧ Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 5 t = s ∧ (∀ w : ℂ, dist w z < r₀ → (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10 w = w ↔ w = s ∨ w = t)) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) t = starRingEnd ℂ (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) s) ∧ deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) s ≠ 1 ∧ |((2 * (Real.pi : ℂ) * Complex.I) / Complex.log (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar a) 10) s)).im| ≤ B₀ := by
  intro c z _ _ hfix _ hd hdd _
  exact Submission.Obl.transit_gate_root_pair.gate_pair c z hfix hd hdd
