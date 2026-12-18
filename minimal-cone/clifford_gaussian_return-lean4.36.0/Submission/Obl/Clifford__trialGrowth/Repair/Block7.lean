import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Block5

import Submission.Lib.CliffordFixed.Block7

/-! ## Comparison with rows 105 through 113 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals7 : List (List ℤ) := [Rounded.row105, Rounded.row106, Rounded.row107, Rounded.row108, Rounded.row109, Rounded.row110, Rounded.row111, Rounded.row112, Rounded.row113]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified105 : checkRow 105 Rounded.row105 (unscale 105 q105) := by decide +kernel
theorem verified106 : checkRow 106 Rounded.row106 (unscale 106 q106) := by decide +kernel
theorem verified107 : checkRow 107 Rounded.row107 (unscale 107 q107) := by decide +kernel
theorem verified108 : checkRow 108 Rounded.row108 (unscale 108 q108) := by decide +kernel
theorem verified109 : checkRow 109 Rounded.row109 (unscale 109 q109) := by decide +kernel
theorem verified110 : checkRow 110 Rounded.row110 (unscale 110 q110) := by decide +kernel
theorem verified111 : checkRow 111 Rounded.row111 (unscale 111 q111) := by decide +kernel
theorem verified112 : checkRow 112 Rounded.row112 (unscale 112 q112) := by decide +kernel
theorem verified113 : checkRow 113 Rounded.row113 (unscale 113 q113) := by decide +kernel

theorem checks7 : checkAll 105 originals7 quotients7 :=
  (includeChecked verified105
    (includeChecked verified106
    (includeChecked verified107
    (includeChecked verified108
    (includeChecked verified109
    (includeChecked verified110
    (includeChecked verified111
    (includeChecked verified112
    (includeChecked verified113
    (show checkAll 114 [] [] from rfl))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
