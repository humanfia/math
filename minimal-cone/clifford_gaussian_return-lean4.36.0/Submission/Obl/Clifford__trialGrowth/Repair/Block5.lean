import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Block3

import Submission.Lib.CliffordFixed.Block5

/-! ## Comparison with rows 75 through 89 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals5 : List (List ℤ) := [Rounded.row75, Rounded.row76, Rounded.row77, Rounded.row78, Rounded.row79, Rounded.row80, Rounded.row81, Rounded.row82, Rounded.row83, Rounded.row84, Rounded.row85, Rounded.row86, Rounded.row87, Rounded.row88, Rounded.row89]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified75 : checkRow 75 Rounded.row75 (unscale 75 q75) := by decide +kernel
theorem verified76 : checkRow 76 Rounded.row76 (unscale 76 q76) := by decide +kernel
theorem verified77 : checkRow 77 Rounded.row77 (unscale 77 q77) := by decide +kernel
theorem verified78 : checkRow 78 Rounded.row78 (unscale 78 q78) := by decide +kernel
theorem verified79 : checkRow 79 Rounded.row79 (unscale 79 q79) := by decide +kernel
theorem verified80 : checkRow 80 Rounded.row80 (unscale 80 q80) := by decide +kernel
theorem verified81 : checkRow 81 Rounded.row81 (unscale 81 q81) := by decide +kernel
theorem verified82 : checkRow 82 Rounded.row82 (unscale 82 q82) := by decide +kernel
theorem verified83 : checkRow 83 Rounded.row83 (unscale 83 q83) := by decide +kernel
theorem verified84 : checkRow 84 Rounded.row84 (unscale 84 q84) := by decide +kernel
theorem verified85 : checkRow 85 Rounded.row85 (unscale 85 q85) := by decide +kernel
theorem verified86 : checkRow 86 Rounded.row86 (unscale 86 q86) := by decide +kernel
theorem verified87 : checkRow 87 Rounded.row87 (unscale 87 q87) := by decide +kernel
theorem verified88 : checkRow 88 Rounded.row88 (unscale 88 q88) := by decide +kernel
theorem verified89 : checkRow 89 Rounded.row89 (unscale 89 q89) := by decide +kernel

theorem checks5 : checkAll 75 originals5 quotients5 :=
  (includeChecked verified75
    (includeChecked verified76
    (includeChecked verified77
    (includeChecked verified78
    (includeChecked verified79
    (includeChecked verified80
    (includeChecked verified81
    (includeChecked verified82
    (includeChecked verified83
    (includeChecked verified84
    (includeChecked verified85
    (includeChecked verified86
    (includeChecked verified87
    (includeChecked verified88
    (includeChecked verified89
    (show checkAll 90 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
