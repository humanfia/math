import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Block1

import Submission.Lib.CliffordFixed.Block3

/-! ## Comparison with rows 45 through 59 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals3 : List (List ℤ) := [Rounded.row45, Rounded.row46, Rounded.row47, Rounded.row48, Rounded.row49, Rounded.row50, Rounded.row51, Rounded.row52, Rounded.row53, Rounded.row54, Rounded.row55, Rounded.row56, Rounded.row57, Rounded.row58, Rounded.row59]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified45 : checkRow 45 Rounded.row45 (unscale 45 q45) := by decide +kernel
theorem verified46 : checkRow 46 Rounded.row46 (unscale 46 q46) := by decide +kernel
theorem verified47 : checkRow 47 Rounded.row47 (unscale 47 q47) := by decide +kernel
theorem verified48 : checkRow 48 Rounded.row48 (unscale 48 q48) := by decide +kernel
theorem verified49 : checkRow 49 Rounded.row49 (unscale 49 q49) := by decide +kernel
theorem verified50 : checkRow 50 Rounded.row50 (unscale 50 q50) := by decide +kernel
theorem verified51 : checkRow 51 Rounded.row51 (unscale 51 q51) := by decide +kernel
theorem verified52 : checkRow 52 Rounded.row52 (unscale 52 q52) := by decide +kernel
theorem verified53 : checkRow 53 Rounded.row53 (unscale 53 q53) := by decide +kernel
theorem verified54 : checkRow 54 Rounded.row54 (unscale 54 q54) := by decide +kernel
theorem verified55 : checkRow 55 Rounded.row55 (unscale 55 q55) := by decide +kernel
theorem verified56 : checkRow 56 Rounded.row56 (unscale 56 q56) := by decide +kernel
theorem verified57 : checkRow 57 Rounded.row57 (unscale 57 q57) := by decide +kernel
theorem verified58 : checkRow 58 Rounded.row58 (unscale 58 q58) := by decide +kernel
theorem verified59 : checkRow 59 Rounded.row59 (unscale 59 q59) := by decide +kernel

theorem checks3 : checkAll 45 originals3 quotients3 :=
  (includeChecked verified45
    (includeChecked verified46
    (includeChecked verified47
    (includeChecked verified48
    (includeChecked verified49
    (includeChecked verified50
    (includeChecked verified51
    (includeChecked verified52
    (includeChecked verified53
    (includeChecked verified54
    (includeChecked verified55
    (includeChecked verified56
    (includeChecked verified57
    (includeChecked verified58
    (includeChecked verified59
    (show checkAll 60 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
