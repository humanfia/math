import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L4

/-! ## Degree 10 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level10

def row0 : List ℤ := [Int.ofNat 6905181, Int.negSucc 1644521, Int.ofNat 417723,
  Int.negSucc 96499, Int.ofNat 23213, Int.negSucc 4472,
  Int.negSucc 320, Int.ofNat 844, Int.negSucc 596,
  Int.ofNat 362, Int.negSucc 184]

def row1 : List ℤ := [Int.negSucc 4234024, Int.ofNat 3596750, Int.negSucc 2478044,
  Int.ofNat 1454488, Int.negSucc 745889, Int.ofNat 336803,
  Int.negSucc 130463, Int.ofNat 39630, Int.negSucc 7286]

def row2 : List ℤ := [Int.ofNat 439766, Int.negSucc 479407, Int.ofNat 488378,
  Int.negSucc 376707, Int.ofNat 204155, Int.negSucc 71567,
  Int.ofNat 12663]

def row3 : List ℤ := [Int.negSucc 513072, Int.ofNat 415229, Int.negSucc 217193,
  Int.ofNat 68257, Int.negSucc 10028]

def row4 : List ℤ := [Int.negSucc 24906, Int.ofNat 17129, Int.negSucc 4733]

def row5 : List ℤ := [Int.negSucc 2]

def data : List (List ℤ) := [adjust 22 0 row0,
  adjust 22 1 row1,
  adjust 22 2 row2,
  adjust 22 3 row3,
  adjust 22 4 row4,
  adjust 22 5 row5]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 1000000000000

theorem cost0 : Charge 10 0 Rounded.row0 (adjust 22 0 row0) 62407948 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 10 1 Rounded.row1 (adjust 22 1 row1) 901317776 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 10 2 Rounded.row2 (adjust 22 2 row2) 626615625 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 10 3 Rounded.row3 (adjust 22 3 row3) 95312631 scale := by
  unfold Charge
  decide +kernel

theorem cost4 : Charge 10 4 Rounded.row4 (adjust 22 4 row4) 146699214 scale := by
  unfold Charge
  decide +kernel

theorem cost5 : Charge 10 5 Rounded.row5 (adjust 22 5 row5) 48993163 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 10 6 (Rounded.input.drop 6) [] 13293892 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 10 Rounded.input data 19 10000 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    (includeRow cost4 (includeRow cost5 last))))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 10 (19/10000) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level10
