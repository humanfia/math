import ChallengeDeps
import Submission.Helpers
import Submission.Obl.lower_bound
import Submission.Obl.good_exists
import Submission.Obl.good_card
open Imo2022P6
open scoped Cardinal

namespace Submission

/-- The glue of the split: `lower_bound` gives the lower half of `IsLeast`, while
`good_exists` supplies a square satisfying the local condition of `good_card`, which fixes
the value `answer n` and hence the membership half. -/
theorem imo2022_p6 {n : ℕ+} :
    IsLeast {k : ℕ | ∃ ns : NordicSquare n, #ns.UphillPath = k} (answer n) := by
  constructor
  · obtain ⟨ns, hg⟩ := good_exists n
    exact ⟨ns, good_card n ns hg⟩
  · rintro k ⟨ns, hk⟩
    have h := lower_bound n ns
    rw [hk] at h
    exact Nat.cast_le.mp h

end Submission
