import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Lib.CliffordFixed.Block1

/-! ## Comparison with rows 15 through 29 of the fixed polynomial -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High
open Submission.Lib.CliffordFixed

def originals1 : List (List ℤ) := [Rounded.row15, Rounded.row16, Rounded.row17, Rounded.row18, Rounded.row19, Rounded.row20, Rounded.row21, Rounded.row22, Rounded.row23, Rounded.row24, Rounded.row25, Rounded.row26, Rounded.row27, Rounded.row28, Rounded.row29]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verified15 : checkRow 15 Rounded.row15 (unscale 15 q15) := by decide +kernel
theorem verified16 : checkRow 16 Rounded.row16 (unscale 16 q16) := by decide +kernel
theorem verified17 : checkRow 17 Rounded.row17 (unscale 17 q17) := by decide +kernel
theorem verified18 : checkRow 18 Rounded.row18 (unscale 18 q18) := by decide +kernel
theorem verified19 : checkRow 19 Rounded.row19 (unscale 19 q19) := by decide +kernel
theorem verified20 : checkRow 20 Rounded.row20 (unscale 20 q20) := by decide +kernel
theorem verified21 : checkRow 21 Rounded.row21 (unscale 21 q21) := by decide +kernel
theorem verified22 : checkRow 22 Rounded.row22 (unscale 22 q22) := by decide +kernel
theorem verified23 : checkRow 23 Rounded.row23 (unscale 23 q23) := by decide +kernel
theorem verified24 : checkRow 24 Rounded.row24 (unscale 24 q24) := by decide +kernel
theorem verified25 : checkRow 25 Rounded.row25 (unscale 25 q25) := by decide +kernel
theorem verified26 : checkRow 26 Rounded.row26 (unscale 26 q26) := by decide +kernel
theorem verified27 : checkRow 27 Rounded.row27 (unscale 27 q27) := by decide +kernel
theorem verified28 : checkRow 28 Rounded.row28 (unscale 28 q28) := by decide +kernel
theorem verified29 : checkRow 29 Rounded.row29 (unscale 29 q29) := by decide +kernel

theorem checks1 : checkAll 15 originals1 quotients1 :=
  (includeChecked verified15
    (includeChecked verified16
    (includeChecked verified17
    (includeChecked verified18
    (includeChecked verified19
    (includeChecked verified20
    (includeChecked verified21
    (includeChecked verified22
    (includeChecked verified23
    (includeChecked verified24
    (includeChecked verified25
    (includeChecked verified26
    (includeChecked verified27
    (includeChecked verified28
    (includeChecked verified29
    (show checkAll 30 [] [] from rfl))))))))))))))))

end Submission.Obl.Clifford__trialGrowth.Repair.High
