-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S14To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S14.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S15.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S16.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S16.Group04

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S14

open DiskReplay Stages.S14
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left14Expanded Audit.Pointers.S14.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 13 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3
  · exact expanded4
  · exact expanded5
  · exact expanded6
  · exact expanded7
  · exact expanded8
  · exact expanded9
  · exact expanded10
  · exact expanded11
  · exact expanded12

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left14Reduced Audit.Pointers.S14.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 13 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3
  · exact reduced4
  · exact reduced5
  · exact reduced6
  · exact reduced7
  · exact reduced8
  · exact reduced9
  · exact reduced10
  · exact reduced11
  · exact reduced12

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S14

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S15

open DiskReplay Stages.S15
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left15Expanded Audit.Pointers.S15.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 13 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3
  · exact expanded4
  · exact expanded5
  · exact expanded6
  · exact expanded7
  · exact expanded8
  · exact expanded9
  · exact expanded10
  · exact expanded11
  · exact expanded12

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left15Reduced Audit.Pointers.S15.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 13 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3
  · exact reduced4
  · exact reduced5
  · exact reduced6
  · exact reduced7
  · exact reduced8
  · exact reduced9
  · exact reduced10
  · exact reduced11
  · exact reduced12

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S15

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S16

open DiskReplay Stages.S16
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left16Expanded Audit.Pointers.S16.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 17 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3
  · exact expanded4
  · exact expanded5
  · exact expanded6
  · exact expanded7
  · exact expanded8
  · exact expanded9
  · exact expanded10
  · exact expanded11
  · exact expanded12
  · exact expanded13
  · exact expanded14
  · exact expanded15
  · exact expanded16

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left16Reduced Audit.Pointers.S16.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 17 (by decide) (by decide +kernel)
  intro k
  fin_cases k
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3
  · exact reduced4
  · exact reduced5
  · exact reduced6
  · exact reduced7
  · exact reduced8
  · exact reduced9
  · exact reduced10
  · exact reduced11
  · exact reduced12
  · exact reduced13
  · exact reduced14
  · exact reduced15
  · exact reduced16

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S16

end
