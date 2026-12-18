import Submission.Obl.Clifford__trialGrowth.Repair.Window
import Submission.Obl.Clifford__trialGrowth.Repair.Result

/-! ## The window-data comparison for the compatible polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
theorem short_checked : shortTests Rounded.input := by
  unfold shortTests
  decide +kernel

theorem fits_corrected : Submission.Lib.CliffordJetTable.Fits corrected := fits checked short_checked

end Submission.Obl.Clifford__trialGrowth.Repair.High
