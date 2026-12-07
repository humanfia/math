-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S21.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S21.Group04To06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S22.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S22.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S22.Group08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S23.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S23.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S23.Group08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S24.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S24.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S24.Group08

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S21

open DiskReplay Stages.S21
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left21Expanded Audit.Pointers.S21.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 27 (by decide) (by decide +kernel)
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

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left21Reduced Audit.Pointers.S21.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 27 (by decide) (by decide +kernel)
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S21

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S22

open DiskReplay Stages.S22
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left22Expanded Audit.Pointers.S22.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 34 (by decide) (by decide +kernel)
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
  · exact expanded30
  · exact expanded31
  · exact expanded32
  · exact expanded33

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left22Reduced Audit.Pointers.S22.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 34 (by decide) (by decide +kernel)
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
  · exact reduced30
  · exact reduced31
  · exact reduced32
  · exact reduced33

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S22

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S23

open DiskReplay Stages.S23
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left23Expanded Audit.Pointers.S23.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 34 (by decide) (by decide +kernel)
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
  · exact expanded30
  · exact expanded31
  · exact expanded32
  · exact expanded33

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left23Reduced Audit.Pointers.S23.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 34 (by decide) (by decide +kernel)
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
  · exact reduced30
  · exact reduced31
  · exact reduced32
  · exact reduced33

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S23

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S24

open DiskReplay Stages.S24
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false left24Expanded Audit.Pointers.S24.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 36 (by decide) (by decide +kernel)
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
  · exact expanded30
  · exact expanded31
  · exact expanded32
  · exact expanded33
  · exact expanded34
  · exact expanded35

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true left24Reduced Audit.Pointers.S24.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 36 (by decide) (by decide +kernel)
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
  · exact reduced30
  · exact reduced31
  · exact reduced32
  · exact reduced33
  · exact reduced34
  · exact reduced35

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S24

end
