import ChallengeDeps
import Submission

open Imo2022P6
open scoped Cardinal

theorem imo2022_p6 {n : ℕ+} :
    IsLeast {k : ℕ | ∃ ns : NordicSquare n, #ns.UphillPath = k} (answer n) := by
  exact Submission.imo2022_p6
