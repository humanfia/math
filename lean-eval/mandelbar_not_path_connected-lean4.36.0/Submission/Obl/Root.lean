import Submission.Port.RealIrreducible
import ChallengeDeps
import Submission.Helpers
import Submission.Obl.exists_wake
import Submission.Obl.cW_mem_mandelbar
import Submission.Obl.not_joinedIn_of_noCord
import Submission.Obl.zero_mem_mandelbar


open LeanEval.ComplexAnalysis
open Function

namespace Submission

/-- Root glue: `cW` (in the wake `B`) and `0` (outside `closure B`) are two points of the
tricorn that no path inside the tricorn joins. Uses the four children alone (no seed import:
the children's types name nothing of the seed). -/
theorem mandelbar_not_path_connected : ¬ IsPathConnected Mandelbar := by
  obtain ⟨B, hBo, hcW, h0, hcord⟩ := Submission.exists_wake
  intro hP
  exact Submission.not_joinedIn_of_noCord hBo hcW h0 hcord
    (hP.joinedIn _ Submission.cW_mem_mandelbar _ Submission.zero_mem_mandelbar)

end Submission
