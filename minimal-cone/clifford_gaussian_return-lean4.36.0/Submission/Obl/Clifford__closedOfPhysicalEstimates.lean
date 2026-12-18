import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordTransport
import Submission.Obl.Clifford__closedOfPhysicalEstimates.Estimates

theorem Submission.Clifford.closedOfPhysicalEstimates : (∀ (f : Submission.Lib.CliffordGraph.Scalar) (δ B : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → 0 < δ → ∀ j : ℕ, ∃ A : ℝ, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ∀ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordGraph.SmoothOdd g → Submission.Lib.CliffordTransport.Guard g δ → (∀ z ∈ Submission.Lib.CliffordGraph.domain g, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j g z‖ ≤ B) → Submission.Lib.CliffordGraph.Prescribed f t g → ∀ z ∈ Submission.Lib.CliffordGraph.domain g, ‖iteratedFDeriv ℝ j g z‖ ≤ A) → ∀ (a f : Submission.Lib.CliffordGraph.Scalar) (η δ : ℝ), 0 < η → 0 < δ → Submission.Lib.CliffordGraph.SmoothOdd a → Submission.Lib.CliffordGraph.SmoothOdd f → (∀ g, Submission.Lib.CliffordTransport.Band a η g → Submission.Lib.CliffordTransport.Guard g δ) → IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ g : Submission.Lib.CliffordGraph.Scalar, Submission.Lib.CliffordTransport.Band a ((1-t)*η) g ∧ Submission.Lib.CliffordGraph.Prescribed f t g} :=
  Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch.Estimates.closed
