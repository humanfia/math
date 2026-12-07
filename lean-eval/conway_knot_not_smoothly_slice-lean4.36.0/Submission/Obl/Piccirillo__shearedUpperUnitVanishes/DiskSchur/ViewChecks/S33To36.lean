-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ViewChecks/S33To36.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurViewData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S33.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S33

abbrev expanded := view DiskReplay.right02Expanded
abbrev reduced := view DiskReplay.right02Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S33

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S34.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S34

abbrev expanded := view DiskReplay.right03Expanded
abbrev reduced := view DiskReplay.right03Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S34

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S35.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S35

abbrev expanded := view DiskReplay.right04Expanded
abbrev reduced := view DiskReplay.right04Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S35

end

section

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/ViewChecks/S36.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S36

abbrev expanded := view DiskReplay.right05Expanded
abbrev reduced := view DiskReplay.right05Reduced

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S36 (stage)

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

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S36

end
