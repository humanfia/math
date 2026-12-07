-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S01To03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S01.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S01

abbrev expanded := view DiskReplay.left01Expanded
abbrev reduced := view DiskReplay.left01Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S01 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S01

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S02.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S02

abbrev expanded := view DiskReplay.left02Expanded
abbrev reduced := view DiskReplay.left02Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S02 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S02

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S03.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S03

abbrev expanded := view DiskReplay.left03Expanded
abbrev reduced := view DiskReplay.left03Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S03 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S03

end
