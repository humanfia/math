-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S05To08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S05.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S05

abbrev expanded := view DiskReplay.left05Expanded
abbrev reduced := view DiskReplay.left05Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S05 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 1 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 1 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S05

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S06.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S06

abbrev expanded := view DiskReplay.left06Expanded
abbrev reduced := view DiskReplay.left06Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 1 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 1 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S06

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S07.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S07

abbrev expanded := view DiskReplay.left07Expanded
abbrev reduced := view DiskReplay.left07Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S07 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 2 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 2 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S07

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S08.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S08

abbrev expanded := view DiskReplay.left08Expanded
abbrev reduced := view DiskReplay.left08Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S08 (stage)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem expanded0 : stage.viewBlock false expanded 0 32 = true := by decide +kernel

private theorem expanded1 : stage.viewBlock false expanded 32 32 = true := by decide +kernel

theorem expanded_checked : stage.ViewChecked false expanded := by
  apply Stage.viewCheckedOfBlocks stage false expanded (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 2 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact expanded0
  · exact expanded1

private theorem reduced0 : stage.viewBlock true reduced 0 32 = true := by decide +kernel

private theorem reduced1 : stage.viewBlock true reduced 32 32 = true := by decide +kernel

theorem reduced_checked : stage.ViewChecked true reduced := by
  apply Stage.viewCheckedOfBlocks stage true reduced (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 32 2 (by decide) (by decide +kernel)
  intro j
  fin_cases j
  · exact reduced0
  · exact reduced1

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S08

end
