-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S09.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S09

abbrev expanded := view DiskReplay.left09Expanded
abbrev reduced := view DiskReplay.left09Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S09 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

private theorem expanded3 : stage.viewBlock false expanded 96 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 4 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 4 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S09

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S10.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S10

abbrev expanded := view DiskReplay.left10Expanded
abbrev reduced := view DiskReplay.left10Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S10 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

private theorem expanded2 : stage.viewBlock false expanded 64 32 = true := by decide +kernel

private theorem expanded3 : stage.viewBlock false expanded 96 32 = true := by decide +kernel

private theorem expanded4 : stage.viewBlock false expanded 128 32 = true := by decide +kernel

private theorem expanded5 : stage.viewBlock false expanded 160 32 = true := by decide +kernel

private theorem expanded6 : stage.viewBlock false expanded 192 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 7 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1
  · exact expanded2
  · exact expanded3
  · exact expanded4
  · exact expanded5
  · exact expanded6

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 7 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1
  · exact reduced2
  · exact reduced3
  · exact reduced4
  · exact reduced5
  · exact reduced6

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S10

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S11.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S11

abbrev expanded := view DiskReplay.left11Expanded
abbrev reduced := view DiskReplay.left11Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S11 (stage)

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

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 8 (by decide) (by decide +kernel)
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

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

private theorem reduced7 : stage.viewBlock true reduced 224 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 8 (by decide) (by decide +kernel)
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S11

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S12.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S12

abbrev expanded := view DiskReplay.left12Expanded
abbrev reduced := view DiskReplay.left12Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S12 (stage)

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

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 8 (by decide) (by decide +kernel)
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

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

private theorem reduced2 : stage.viewBlock true reduced 64 32 = true := by decide +kernel

private theorem reduced3 : stage.viewBlock true reduced 96 32 = true := by decide +kernel

private theorem reduced4 : stage.viewBlock true reduced 128 32 = true := by decide +kernel

private theorem reduced5 : stage.viewBlock true reduced 160 32 = true := by decide +kernel

private theorem reduced6 : stage.viewBlock true reduced 192 32 = true := by decide +kernel

private theorem reduced7 : stage.viewBlock true reduced 224 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 8 (by decide) (by decide +kernel)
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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S12

end
