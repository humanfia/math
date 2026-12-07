-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S57To60.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparison
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S57.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S57.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S57.Group08To10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S58.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S58.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S58.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S58.Group12To14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S59.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S59.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S59.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S59.Group12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S60.Group00To03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S60.Group04To07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S60.Group08To11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S60.Group12To15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S60.Group16

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S57

open DiskReplay Stages.S57
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false right26Expanded Audit.Pointers.S57.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 41 (by decide) (by decide +kernel)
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
  · exact expanded36
  · exact expanded37
  · exact expanded38
  · exact expanded39
  · exact expanded40

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true right26Reduced Audit.Pointers.S57.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 41 (by decide) (by decide +kernel)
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
  · exact reduced36
  · exact reduced37
  · exact reduced38
  · exact reduced39
  · exact reduced40

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S57

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S58

open DiskReplay Stages.S58
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false right27Expanded Audit.Pointers.S58.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 57 (by decide) (by decide +kernel)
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
  · exact expanded36
  · exact expanded37
  · exact expanded38
  · exact expanded39
  · exact expanded40
  · exact expanded41
  · exact expanded42
  · exact expanded43
  · exact expanded44
  · exact expanded45
  · exact expanded46
  · exact expanded47
  · exact expanded48
  · exact expanded49
  · exact expanded50
  · exact expanded51
  · exact expanded52
  · exact expanded53
  · exact expanded54
  · exact expanded55
  · exact expanded56

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true right27Reduced Audit.Pointers.S58.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 57 (by decide) (by decide +kernel)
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
  · exact reduced36
  · exact reduced37
  · exact reduced38
  · exact reduced39
  · exact reduced40
  · exact reduced41
  · exact reduced42
  · exact reduced43
  · exact reduced44
  · exact reduced45
  · exact reduced46
  · exact reduced47
  · exact reduced48
  · exact reduced49
  · exact reduced50
  · exact reduced51
  · exact reduced52
  · exact reduced53
  · exact reduced54
  · exact reduced55
  · exact reduced56

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S58

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S59

open DiskReplay Stages.S59
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false right28Expanded Audit.Pointers.S59.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 64 (by decide) (by decide +kernel)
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
  · exact expanded36
  · exact expanded37
  · exact expanded38
  · exact expanded39
  · exact expanded40
  · exact expanded41
  · exact expanded42
  · exact expanded43
  · exact expanded44
  · exact expanded45
  · exact expanded46
  · exact expanded47
  · exact expanded48
  · exact expanded49
  · exact expanded50
  · exact expanded51
  · exact expanded52
  · exact expanded53
  · exact expanded54
  · exact expanded55
  · exact expanded56
  · exact expanded57
  · exact expanded58
  · exact expanded59
  · exact expanded60
  · exact expanded61
  · exact expanded62
  · exact expanded63

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true right28Reduced Audit.Pointers.S59.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 64 (by decide) (by decide +kernel)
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
  · exact reduced36
  · exact reduced37
  · exact reduced38
  · exact reduced39
  · exact reduced40
  · exact reduced41
  · exact reduced42
  · exact reduced43
  · exact reduced44
  · exact reduced45
  · exact reduced46
  · exact reduced47
  · exact reduced48
  · exact reduced49
  · exact reduced50
  · exact reduced51
  · exact reduced52
  · exact reduced53
  · exact reduced54
  · exact reduced55
  · exact reduced56
  · exact reduced57
  · exact reduced58
  · exact reduced59
  · exact reduced60
  · exact reduced61
  · exact reduced62
  · exact reduced63

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S59

end

section

/- The stored tables and pivot roles are the incoming and outgoing data of
o134/x0351 and o059/x0206. Every retained column entry is located in its incoming row.
The prefix counts certify that these entries exhaust all retained row entries. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S60

open DiskReplay Stages.S60
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Audit.PackedComparison.checked stage false right29Expanded Audit.Pointers.S60.expanded expandedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 65 (by decide) (by decide +kernel)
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
  · exact expanded36
  · exact expanded37
  · exact expanded38
  · exact expanded39
  · exact expanded40
  · exact expanded41
  · exact expanded42
  · exact expanded43
  · exact expanded44
  · exact expanded45
  · exact expanded46
  · exact expanded47
  · exact expanded48
  · exact expanded49
  · exact expanded50
  · exact expanded51
  · exact expanded52
  · exact expanded53
  · exact expanded54
  · exact expanded55
  · exact expanded56
  · exact expanded57
  · exact expanded58
  · exact expanded59
  · exact expanded60
  · exact expanded61
  · exact expanded62
  · exact expanded63
  · exact expanded64

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Audit.PackedComparison.checked stage true right29Reduced Audit.Pointers.S60.reduced reducedMasks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 64 65 (by decide) (by decide +kernel)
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
  · exact reduced36
  · exact reduced37
  · exact reduced38
  · exact reduced39
  · exact reduced40
  · exact reduced41
  · exact reduced42
  · exact reduced43
  · exact reduced44
  · exact reduced45
  · exact reduced46
  · exact reduced47
  · exact reduced48
  · exact reduced49
  · exact reduced50
  · exact reduced51
  · exact reduced52
  · exact reduced53
  · exact reduced54
  · exact reduced55
  · exact reduced56
  · exact reduced57
  · exact reduced58
  · exact reduced59
  · exact reduced60
  · exact reduced61
  · exact reduced62
  · exact reduced63
  · exact reduced64

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S60

end
