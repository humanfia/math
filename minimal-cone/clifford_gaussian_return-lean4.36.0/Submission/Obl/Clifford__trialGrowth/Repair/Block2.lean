import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.High
import Submission.Obl.Clifford__trialGrowth.Repair.Block0

import Submission.Lib.CliffordFixed.Block2

/-! ## Comparison with rows 30 through 44 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals2 : List (List ℤ) := [Rounded.row30, Rounded.row31, Rounded.row32, Rounded.row33, Rounded.row34, Rounded.row35, Rounded.row36, Rounded.row37, Rounded.row38, Rounded.row39, Rounded.row40, Rounded.row41, Rounded.row42, Rounded.row43, Rounded.row44]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified30 : checkRow 30 Rounded.row30 (unscale 30 q30) := by decide +kernel
theorem verified31 : checkRow 31 Rounded.row31 (unscale 31 q31) := by decide +kernel
theorem verified32 : checkRow 32 Rounded.row32 (unscale 32 q32) := by decide +kernel
theorem verified33 : checkRow 33 Rounded.row33 (unscale 33 q33) := by decide +kernel
theorem verified34 : checkRow 34 Rounded.row34 (unscale 34 q34) := by decide +kernel
theorem verified35 : checkRow 35 Rounded.row35 (unscale 35 q35) := by decide +kernel
theorem verified36 : checkRow 36 Rounded.row36 (unscale 36 q36) := by decide +kernel
theorem verified37 : checkRow 37 Rounded.row37 (unscale 37 q37) := by decide +kernel
theorem verified38 : checkRow 38 Rounded.row38 (unscale 38 q38) := by decide +kernel
theorem verified39 : checkRow 39 Rounded.row39 (unscale 39 q39) := by decide +kernel
theorem verified40 : checkRow 40 Rounded.row40 (unscale 40 q40) := by decide +kernel
theorem verified41 : checkRow 41 Rounded.row41 (unscale 41 q41) := by decide +kernel
theorem verified42 : checkRow 42 Rounded.row42 (unscale 42 q42) := by decide +kernel
theorem verified43 : checkRow 43 Rounded.row43 (unscale 43 q43) := by decide +kernel
theorem verified44 : checkRow 44 Rounded.row44 (unscale 44 q44) := by decide +kernel

theorem checks2 : checkAll 30 originals2 quotients2 :=
  (includeChecked verified30
    (includeChecked verified31
    (includeChecked verified32
    (includeChecked verified33
    (includeChecked verified34
    (includeChecked verified35
    (includeChecked verified36
    (includeChecked verified37
    (includeChecked verified38
    (includeChecked verified39
    (includeChecked verified40
    (includeChecked verified41
    (includeChecked verified42
    (includeChecked verified43
    (includeChecked verified44
    (show checkAll 45 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
