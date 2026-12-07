import Mathlib
import ChallengeDeps
import Submission.Lib.MarkedHandles
import Submission.Obl.Piccirillo__smoothFillingOfRoundTorusBoundary.Reduction
import Submission.Obl.Piccirillo__concordanceOfTorusHomotopy

theorem Submission.Piccirillo.smoothFillingOfRoundTorusBoundary : ∀ r : ℝ, 0 < r → r < 1 → ∀ T : Set LeanEval.KnotTheory.R3, T = Metric.cthickening r Submission.Lib.MarkedHandles.redCircle → ∀ u : T ≃ₜ T, ∃ (v : T ≃ₜ T) (q : OpenPartialHomeomorph LeanEval.KnotTheory.R3 LeanEval.KnotTheory.R3), (∀ x : T, x.val ∈ frontier T → v x = u x) ∧ Submission.Lib.MarkedHandles.redCircle ⊆ q.source ∧ q.source ⊆ interior T ∧ q '' Submission.Lib.MarkedHandles.redCircle = Submission.Lib.MarkedHandles.redCircle ∧ ContDiffOn ℝ (⊤ : ℕ∞) q q.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) q.symm q.target ∧ ∀ x : T, x.val ∈ q.source → (v x).val = q x.val := by
  rintro r hr hr' _ rfl u
  exact Submission.Obl.Piccirillo__smoothFillingOfRoundTorusBoundary.filling_of_concordance
    Submission.Piccirillo.concordanceOfTorusHomotopy hr hr' u
