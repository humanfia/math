import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__coherent_uniform_tests.Uniform
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.coherent_uniform_tests`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__coherent_uniform_tests`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__coherent_uniform_tests/`
belong to this obligation.
-/

theorem Submission.Quartic.coherent_uniform_tests : ∀ (n k d : ℕ) (tests : Fin k → QueryComplexity.DecisionTree n), 1 ≤ n → 1 ≤ k → (∀ j, (tests j).depth ≤ d) → ∃ (w : ℕ) (A : QueryComplexity.QuantumAlgorithm n w (2 * d)), ∀ x : Fin n → Bool, A.acceptProb x = (∑ j : Fin k, if (tests j).eval x = false then (1 : ℝ) else 0) / (k : ℝ) := by
  exact Submission.Obl.Quartic__coherent_uniform_tests.coherent_uniform_tests
