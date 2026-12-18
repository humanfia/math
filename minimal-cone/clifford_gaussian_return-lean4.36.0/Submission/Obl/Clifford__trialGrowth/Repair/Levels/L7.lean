import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L2

/-! ## Degree 7 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level7

def row0 : List ℤ := [Int.ofNat 863148, Int.negSucc 205564, Int.ofNat 52215,
  Int.negSucc 12062, Int.ofNat 2902, Int.negSucc 558,
  Int.negSucc 39, Int.ofNat 106]

def row1 : List ℤ := [Int.negSucc 406278, Int.ofNat 331629, Int.negSucc 205988,
  Int.ofNat 99067, Int.negSucc 34792, Int.ofNat 7101]

def row2 : List ℤ := [Int.negSucc 52262, Int.ofNat 39236, Int.negSucc 16748,
  Int.ofNat 3335]

def row3 : List ℤ := [Int.negSucc 1546, Int.ofNat 770]

def data : List (List ℤ) := [adjust 19 0 row0,
  adjust 19 1 row1,
  adjust 19 2 row2,
  adjust 19 3 row3]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 100000000000

theorem cost0 : Charge 7 0 Rounded.row0 (adjust 19 0 row0) 61590949 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 7 1 Rounded.row1 (adjust 19 1 row1) 802364195 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 7 2 Rounded.row2 (adjust 19 2 row2) 92640594 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 7 3 Rounded.row3 (adjust 19 3 row3) 84728159 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 7 4 (Rounded.input.drop 4) [] 36440840 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 7 Rounded.input data 27 2500 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    last))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 7 (27/2500) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level7
