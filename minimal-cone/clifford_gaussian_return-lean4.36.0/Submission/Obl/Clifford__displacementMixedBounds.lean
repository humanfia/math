import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordDisplacement
import Submission.Lib.CliffordGraph
import Submission.Lib.CliffordJacobi
import Submission.Lib.CliffordProfile
import Submission.Obl.Clifford__displacementMixedBounds.Full

theorem Submission.Clifford.displacementMixedBounds : ∀ (f : Submission.Lib.CliffordGraph.Scalar) (R M : ℝ), Submission.Lib.CliffordGraph.SmoothOdd f → 0 < R → (∀ j : ℕ, ∃ A : ℝ, ∀ (o : Submission.Lib.CliffordJacobi.Point) (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Control o R M i U → ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U → ∀ p ∈ Submission.Lib.CliffordDisplacement.cylinder o (R/2), ‖iteratedFDeriv ℝ j (fun x => U (x,p.2)) p.1‖ ≤ A) → ∀ j : ℕ, ∃ A : ℝ, ∀ (o : Submission.Lib.CliffordJacobi.Point) (i : Fin 5) (U : Submission.Lib.CliffordProfile.Profile), Submission.Lib.CliffordDisplacement.Control o R M i U → ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U → ∀ n : ℕ, n ≤ j → ‖iteratedFDeriv ℝ n U o‖ ≤ A :=
  Submission.Obl.Clifford__displacementMixedBounds.Flow.mixed_bounds
