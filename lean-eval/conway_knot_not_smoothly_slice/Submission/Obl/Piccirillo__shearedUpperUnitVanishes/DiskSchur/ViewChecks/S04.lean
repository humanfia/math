-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S04.Group00

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S04

open DiskReplay Stages.S04
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left04Expanded Audit.Pointers.S04.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 1 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact expanded0

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left04Reduced Audit.Pointers.S04.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 1 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact reduced0

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S04
