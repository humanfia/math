import ChallengeDeps
import Submission

open Imo2023P1

theorem imo2023_p1 : solution_set = { n | 1 < n ∧ ¬n.Prime ∧ Dividable n } := by
  exact Submission.imo2023_p1
