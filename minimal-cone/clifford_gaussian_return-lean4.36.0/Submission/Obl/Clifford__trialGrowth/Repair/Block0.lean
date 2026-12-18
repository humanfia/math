import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Lib.CliffordFixed.Block0

/-! ## Comparison with rows 0 through 14 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals0 : List (List ℤ) := [Rounded.row0, Rounded.row1, Rounded.row2, Rounded.row3, Rounded.row4, Rounded.row5, Rounded.row6, Rounded.row7, Rounded.row8, Rounded.row9, Rounded.row10, Rounded.row11, Rounded.row12, Rounded.row13, Rounded.row14]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified0 : checkRow 0 Rounded.row0 (unscale 0 q0) := by decide +kernel
theorem verified1 : checkRow 1 Rounded.row1 (unscale 1 q1) := by decide +kernel
theorem verified2 : checkRow 2 Rounded.row2 (unscale 2 q2) := by decide +kernel
theorem verified3 : checkRow 3 Rounded.row3 (unscale 3 q3) := by decide +kernel
theorem verified4 : checkRow 4 Rounded.row4 (unscale 4 q4) := by decide +kernel
theorem verified5 : checkRow 5 Rounded.row5 (unscale 5 q5) := by decide +kernel
theorem verified6 : checkRow 6 Rounded.row6 (unscale 6 q6) := by decide +kernel
theorem verified7 : checkRow 7 Rounded.row7 (unscale 7 q7) := by decide +kernel
theorem verified8 : checkRow 8 Rounded.row8 (unscale 8 q8) := by decide +kernel
theorem verified9 : checkRow 9 Rounded.row9 (unscale 9 q9) := by decide +kernel
theorem verified10 : checkRow 10 Rounded.row10 (unscale 10 q10) := by decide +kernel
theorem verified11 : checkRow 11 Rounded.row11 (unscale 11 q11) := by decide +kernel
theorem verified12 : checkRow 12 Rounded.row12 (unscale 12 q12) := by decide +kernel
theorem verified13 : checkRow 13 Rounded.row13 (unscale 13 q13) := by decide +kernel
theorem verified14 : checkRow 14 Rounded.row14 (unscale 14 q14) := by decide +kernel

theorem checks0 : checkAll 0 originals0 quotients0 :=
  (includeChecked verified0
    (includeChecked verified1
    (includeChecked verified2
    (includeChecked verified3
    (includeChecked verified4
    (includeChecked verified5
    (includeChecked verified6
    (includeChecked verified7
    (includeChecked verified8
    (includeChecked verified9
    (includeChecked verified10
    (includeChecked verified11
    (includeChecked verified12
    (includeChecked verified13
    (includeChecked verified14
    (show checkAll 15 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
