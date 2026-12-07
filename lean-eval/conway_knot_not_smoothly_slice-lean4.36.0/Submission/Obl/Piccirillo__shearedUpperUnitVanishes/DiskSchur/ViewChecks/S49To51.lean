-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S49To51.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S50
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S51
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S49.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S49

abbrev expanded := view DiskReplay.right18Expanded
abbrev reduced := view DiskReplay.right18Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

private theorem expanded3 : stage.viewBlock false expanded 96 32 = true := by decide +kernel

private theorem expanded4 : stage.viewBlock false expanded 128 32 = true := by decide +kernel

private theorem expanded5 : stage.viewBlock false expanded 160 32 = true := by decide +kernel

private theorem expanded6 : stage.viewBlock false expanded 192 32 = true := by decide +kernel

private theorem expanded7 : stage.viewBlock false expanded 224 32 = true := by decide +kernel

private theorem expanded8 : stage.viewBlock false expanded 256 32 = true := by decide +kernel

private theorem expanded9 : stage.viewBlock false expanded 288 32 = true := by decide +kernel

private theorem expanded10 : stage.viewBlock false expanded 320 32 = true := by decide +kernel

private theorem expanded11 : stage.viewBlock false expanded 352 32 = true := by decide +kernel

private theorem expanded12 : stage.viewBlock false expanded 384 32 = true := by decide +kernel

private theorem expanded13 : stage.viewBlock false expanded 416 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 14 (by decide) (by decide +kernel)
  intro j
  fin_cases j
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

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

private theorem reduced7 : stage.viewBlock true reduced 224 32 = true := by decide +kernel

private theorem reduced8 : stage.viewBlock true reduced 256 32 = true := by decide +kernel

private theorem reduced9 : stage.viewBlock true reduced 288 32 = true := by decide +kernel

private theorem reduced10 : stage.viewBlock true reduced 320 32 = true := by decide +kernel

private theorem reduced11 : stage.viewBlock true reduced 352 32 = true := by decide +kernel

private theorem reduced12 : stage.viewBlock true reduced 384 32 = true := by decide +kernel

private theorem reduced13 : stage.viewBlock true reduced 416 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 14 (by decide) (by decide +kernel)
  intro j
  fin_cases j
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S49

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S50.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S50

abbrev expanded := view DiskReplay.right19Expanded
abbrev reduced := view DiskReplay.right19Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S50 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

private theorem expanded3 : stage.viewBlock false expanded 96 32 = true := by decide +kernel

private theorem expanded4 : stage.viewBlock false expanded 128 32 = true := by decide +kernel

private theorem expanded5 : stage.viewBlock false expanded 160 32 = true := by decide +kernel

private theorem expanded6 : stage.viewBlock false expanded 192 32 = true := by decide +kernel

private theorem expanded7 : stage.viewBlock false expanded 224 32 = true := by decide +kernel

private theorem expanded8 : stage.viewBlock false expanded 256 32 = true := by decide +kernel

private theorem expanded9 : stage.viewBlock false expanded 288 32 = true := by decide +kernel

private theorem expanded10 : stage.viewBlock false expanded 320 32 = true := by decide +kernel

private theorem expanded11 : stage.viewBlock false expanded 352 32 = true := by decide +kernel

private theorem expanded12 : stage.viewBlock false expanded 384 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 13 (by decide) (by decide +kernel)
  intro j
  fin_cases j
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

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

private theorem reduced7 : stage.viewBlock true reduced 224 32 = true := by decide +kernel

private theorem reduced8 : stage.viewBlock true reduced 256 32 = true := by decide +kernel

private theorem reduced9 : stage.viewBlock true reduced 288 32 = true := by decide +kernel

private theorem reduced10 : stage.viewBlock true reduced 320 32 = true := by decide +kernel

private theorem reduced11 : stage.viewBlock true reduced 352 32 = true := by decide +kernel

private theorem reduced12 : stage.viewBlock true reduced 384 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 13 (by decide) (by decide +kernel)
  intro j
  fin_cases j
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S50

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S51.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S51

abbrev expanded := view DiskReplay.right20Expanded
abbrev reduced := view DiskReplay.right20Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S51 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

private theorem expanded3 : stage.viewBlock false expanded 96 32 = true := by decide +kernel

private theorem expanded4 : stage.viewBlock false expanded 128 32 = true := by decide +kernel

private theorem expanded5 : stage.viewBlock false expanded 160 32 = true := by decide +kernel

private theorem expanded6 : stage.viewBlock false expanded 192 32 = true := by decide +kernel

private theorem expanded7 : stage.viewBlock false expanded 224 32 = true := by decide +kernel

private theorem expanded8 : stage.viewBlock false expanded 256 32 = true := by decide +kernel

private theorem expanded9 : stage.viewBlock false expanded 288 32 = true := by decide +kernel

private theorem expanded10 : stage.viewBlock false expanded 320 32 = true := by decide +kernel

private theorem expanded11 : stage.viewBlock false expanded 352 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 12 (by decide) (by decide +kernel)
  intro j
  fin_cases j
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

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

private theorem reduced7 : stage.viewBlock true reduced 224 32 = true := by decide +kernel

private theorem reduced8 : stage.viewBlock true reduced 256 32 = true := by decide +kernel

private theorem reduced9 : stage.viewBlock true reduced 288 32 = true := by decide +kernel

private theorem reduced10 : stage.viewBlock true reduced 320 32 = true := by decide +kernel

private theorem reduced11 : stage.viewBlock true reduced 352 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 12 (by decide) (by decide +kernel)
  intro j
  fin_cases j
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S51

end
