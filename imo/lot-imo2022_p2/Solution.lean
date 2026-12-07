import ChallengeDeps
import Submission

open Imo2022P2

theorem imo2022_p2 (f : ℝ+ → ℝ+) :
    f ∈ solution_set ↔
    ∀ x, ∃! y, x * f y + y * f x ≤ ⟨2, two_pos⟩ := by
  exact Submission.imo2022_p2 f
