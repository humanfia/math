-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S41To44.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S41
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S42
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S43
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S44
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S41.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S41

abbrev expanded := view DiskReplay.right10Expanded
abbrev reduced := view DiskReplay.right10Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S41 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 3 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1
  · exact expanded2

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 3 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1
  · exact reduced2

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S41

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S42.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S42

abbrev expanded := view DiskReplay.right11Expanded
abbrev reduced := view DiskReplay.right11Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S42 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 3 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1
  · exact expanded2

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 3 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1
  · exact reduced2

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S42

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S43.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S43

abbrev expanded := view DiskReplay.right12Expanded
abbrev reduced := view DiskReplay.right12Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S43 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

private theorem expanded3 : stage.viewBlock false expanded 96 32 = true := by decide +kernel

private theorem expanded4 : stage.viewBlock false expanded 128 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 5 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3
  · exact expanded4

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 5 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3
  · exact reduced4

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S43

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S44.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S44

abbrev expanded := view DiskReplay.right13Expanded
abbrev reduced := view DiskReplay.right13Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S44 (stage)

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

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 9 (by decide) (by decide +kernel)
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

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

private theorem reduced7 : stage.viewBlock true reduced 224 32 = true := by decide +kernel

private theorem reduced8 : stage.viewBlock true reduced 256 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 9 (by decide) (by decide +kernel)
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S44

end
