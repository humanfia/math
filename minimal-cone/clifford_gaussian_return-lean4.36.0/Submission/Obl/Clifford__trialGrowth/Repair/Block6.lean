import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Block4

import Submission.Lib.CliffordFixed.Block6

/-! ## Comparison with rows 90 through 104 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals6 : List (List ℤ) := [Rounded.row90, Rounded.row91, Rounded.row92, Rounded.row93, Rounded.row94, Rounded.row95, Rounded.row96, Rounded.row97, Rounded.row98, Rounded.row99, Rounded.row100, Rounded.row101, Rounded.row102, Rounded.row103, Rounded.row104]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified90 : checkRow 90 Rounded.row90 (unscale 90 q90) := by decide +kernel
theorem verified91 : checkRow 91 Rounded.row91 (unscale 91 q91) := by decide +kernel
theorem verified92 : checkRow 92 Rounded.row92 (unscale 92 q92) := by decide +kernel
theorem verified93 : checkRow 93 Rounded.row93 (unscale 93 q93) := by decide +kernel
theorem verified94 : checkRow 94 Rounded.row94 (unscale 94 q94) := by decide +kernel
theorem verified95 : checkRow 95 Rounded.row95 (unscale 95 q95) := by decide +kernel
theorem verified96 : checkRow 96 Rounded.row96 (unscale 96 q96) := by decide +kernel
theorem verified97 : checkRow 97 Rounded.row97 (unscale 97 q97) := by decide +kernel
theorem verified98 : checkRow 98 Rounded.row98 (unscale 98 q98) := by decide +kernel
theorem verified99 : checkRow 99 Rounded.row99 (unscale 99 q99) := by decide +kernel
theorem verified100 : checkRow 100 Rounded.row100 (unscale 100 q100) := by decide +kernel
theorem verified101 : checkRow 101 Rounded.row101 (unscale 101 q101) := by decide +kernel
theorem verified102 : checkRow 102 Rounded.row102 (unscale 102 q102) := by decide +kernel
theorem verified103 : checkRow 103 Rounded.row103 (unscale 103 q103) := by decide +kernel
theorem verified104 : checkRow 104 Rounded.row104 (unscale 104 q104) := by decide +kernel

theorem checks6 : checkAll 90 originals6 quotients6 :=
  (includeChecked verified90
    (includeChecked verified91
    (includeChecked verified92
    (includeChecked verified93
    (includeChecked verified94
    (includeChecked verified95
    (includeChecked verified96
    (includeChecked verified97
    (includeChecked verified98
    (includeChecked verified99
    (includeChecked verified100
    (includeChecked verified101
    (includeChecked verified102
    (includeChecked verified103
    (includeChecked verified104
    (show checkAll 105 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
