import ChallengeDeps
import Submission

open Imo2024P5
variable {N : ℕ}

theorem imo2024_p5 : IsLeast {k | ∃ s : Strategy 2022, s.ForcesWinIn k} answer := by
  exact Submission.imo2024_p5
