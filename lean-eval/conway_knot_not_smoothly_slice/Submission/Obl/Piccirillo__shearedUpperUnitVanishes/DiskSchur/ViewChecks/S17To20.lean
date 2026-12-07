-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S17.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S18.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S18.Group04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S19.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S19.Group04To05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S20.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S20.Group04To07

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S17

open DiskReplay Stages.S17
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left17Expanded Audit.Pointers.S17.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 16 (by decide) (by decide +kernel)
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

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left17Reduced Audit.Pointers.S17.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 16 (by decide) (by decide +kernel)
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S17

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S18

open DiskReplay Stages.S18
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left18Expanded Audit.Pointers.S18.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 18 (by decide) (by decide +kernel)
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
  · exact expanded17

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left18Reduced Audit.Pointers.S18.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 18 (by decide) (by decide +kernel)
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
  · exact reduced17

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S18

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S19

open DiskReplay Stages.S19
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left19Expanded Audit.Pointers.S19.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 21 (by decide) (by decide +kernel)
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
  · exact expanded17
  · exact expanded18
  · exact expanded19
  · exact expanded20

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left19Reduced Audit.Pointers.S19.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 21 (by decide) (by decide +kernel)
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
  · exact reduced17
  · exact reduced18
  · exact reduced19
  · exact reduced20

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S19

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S20

open DiskReplay Stages.S20
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left20Expanded Audit.Pointers.S20.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 30 (by decide) (by decide +kernel)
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
  · exact expanded17
  · exact expanded18
  · exact expanded19
  · exact expanded20
  · exact expanded21
  · exact expanded22
  · exact expanded23
  · exact expanded24
  · exact expanded25
  · exact expanded26
  · exact expanded27
  · exact expanded28
  · exact expanded29

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left20Reduced Audit.Pointers.S20.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 30 (by decide) (by decide +kernel)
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
  · exact reduced17
  · exact reduced18
  · exact reduced19
  · exact reduced20
  · exact reduced21
  · exact reduced22
  · exact reduced23
  · exact reduced24
  · exact reduced25
  · exact reduced26
  · exact reduced27
  · exact reduced28
  · exact reduced29

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S20

end
