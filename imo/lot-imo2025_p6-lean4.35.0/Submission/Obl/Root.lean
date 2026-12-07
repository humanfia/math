import ChallengeDeps
import Submission.Helpers
import Submission.Obl.lower_bound
import Submission.Obl.upper_bound
open Imo2025P6
open Finset Function

namespace Submission

/-- IMO 2025 Problem 6: the minimum number of tiles for the 2025 x 2025 board
is `solution_value = 2112`.  The two halves are the split's children:
`Submission.lower_bound` (every valid configuration has at least 2112 tiles)
and `Submission.upper_bound` (an explicit configuration with at most 2112
tiles). -/
theorem imo2025_p6 : IsMinMatildaCount 2025 solution_value := by
  constructor
  · intro all_black partition h
    exact Submission.lower_bound all_black partition h
  · obtain ⟨all_black, partition, hvalid, hle⟩ := Submission.upper_bound
    exact ⟨all_black, partition, hvalid,
      le_antisymm hle (Submission.lower_bound all_black partition hvalid)⟩

end Submission
