import ChallengeDeps
import Submission

open Imo2025P5

theorem imo2025_p5 :
    ({c : ℝ | ∃ s : Strategy, s.Winning c 0}, {c : ℝ | ∃ s : Strategy, s.Winning c 1}) =
      answer := by
  exact Submission.imo2025_p5
