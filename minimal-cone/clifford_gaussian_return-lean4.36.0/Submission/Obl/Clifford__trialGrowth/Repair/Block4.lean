import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Block2

import Submission.Lib.CliffordFixed.Block4

/-! ## Comparison with rows 60 through 74 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals4 : List (List ℤ) := [Rounded.row60, Rounded.row61, Rounded.row62, Rounded.row63, Rounded.row64, Rounded.row65, Rounded.row66, Rounded.row67, Rounded.row68, Rounded.row69, Rounded.row70, Rounded.row71, Rounded.row72, Rounded.row73, Rounded.row74]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified60 : checkRow 60 Rounded.row60 (unscale 60 q60) := by decide +kernel
theorem verified61 : checkRow 61 Rounded.row61 (unscale 61 q61) := by decide +kernel
theorem verified62 : checkRow 62 Rounded.row62 (unscale 62 q62) := by decide +kernel
theorem verified63 : checkRow 63 Rounded.row63 (unscale 63 q63) := by decide +kernel
theorem verified64 : checkRow 64 Rounded.row64 (unscale 64 q64) := by decide +kernel
theorem verified65 : checkRow 65 Rounded.row65 (unscale 65 q65) := by decide +kernel
theorem verified66 : checkRow 66 Rounded.row66 (unscale 66 q66) := by decide +kernel
theorem verified67 : checkRow 67 Rounded.row67 (unscale 67 q67) := by decide +kernel
theorem verified68 : checkRow 68 Rounded.row68 (unscale 68 q68) := by decide +kernel
theorem verified69 : checkRow 69 Rounded.row69 (unscale 69 q69) := by decide +kernel
theorem verified70 : checkRow 70 Rounded.row70 (unscale 70 q70) := by decide +kernel
theorem verified71 : checkRow 71 Rounded.row71 (unscale 71 q71) := by decide +kernel
theorem verified72 : checkRow 72 Rounded.row72 (unscale 72 q72) := by decide +kernel
theorem verified73 : checkRow 73 Rounded.row73 (unscale 73 q73) := by decide +kernel
theorem verified74 : checkRow 74 Rounded.row74 (unscale 74 q74) := by decide +kernel

theorem checks4 : checkAll 60 originals4 quotients4 :=
  (includeChecked verified60
    (includeChecked verified61
    (includeChecked verified62
    (includeChecked verified63
    (includeChecked verified64
    (includeChecked verified65
    (includeChecked verified66
    (includeChecked verified67
    (includeChecked verified68
    (includeChecked verified69
    (includeChecked verified70
    (includeChecked verified71
    (includeChecked verified72
    (includeChecked verified73
    (includeChecked verified74
    (show checkAll 75 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
