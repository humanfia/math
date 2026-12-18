import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L7

/-! ## Degree 13 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level13

def row0 : List ℤ := [Int.ofNat 110482891, Int.negSucc 26312345, Int.ofNat 6683569,
  Int.negSucc 1544002, Int.ofNat 371404, Int.negSucc 71566,
  Int.negSucc 5138, Int.ofNat 13504, Int.negSucc 9550,
  Int.ofNat 5788, Int.negSucc 2953, Int.ofNat 1271,
  Int.negSucc 491, Int.ofNat 143]

def row1 : List ℤ := [Int.negSucc 71442226, Int.ofNat 61162243, Int.negSucc 43019824,
  Int.ofNat 26262467, Int.negSucc 14442240, Int.ofNat 7357000,
  Int.negSucc 3509303, Int.ofNat 1554590, Int.negSucc 625915,
  Int.ofNat 219920, Int.negSucc 61450, Int.ofNat 10515]

def row2 : List ℤ := [Int.ofNat 76444968, Int.negSucc 73501841, Int.ofNat 63845588,
  Int.negSucc 48497578, Int.ofNat 31530955, Int.negSucc 17281742,
  Int.ofNat 7816574, Int.negSucc 2792340, Int.ofNat 713680,
  Int.negSucc 99517]

def row3 : List ℤ := [Int.ofNat 20755745, Int.negSucc 19898555, Int.ofNat 16844950,
  Int.negSucc 11692274, Int.ofNat 6239365, Int.negSucc 2402474,
  Int.ofNat 601832, Int.negSucc 75010]

def row4 : List ℤ := [Int.negSucc 9260603, Int.ofNat 7738643, Int.negSucc 4461901,
  Int.ofNat 1697847, Int.negSucc 382407, Int.ofNat 37800]

def row5 : List ℤ := [Int.negSucc 864014, Int.ofNat 667851, Int.negSucc 292692,
  Int.ofNat 56977]

def row6 : List ℤ := [Int.negSucc 406, Int.ofNat 223]

def data : List (List ℤ) := [adjust 26 0 row0,
  adjust 26 1 row1,
  adjust 26 2 row2,
  adjust 26 3 row3,
  adjust 26 4 row4,
  adjust 26 5 row5,
  adjust 26 6 row6]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 10000000000000

theorem cost0 : Charge 13 0 Rounded.row0 (adjust 26 0 row0) 47281443 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 13 1 Rounded.row1 (adjust 26 1 row1) 663073214 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 13 2 Rounded.row2 (adjust 26 2 row2) 1610318006 scale := by
  unfold Charge
  decide +kernel

theorem cost3 : Charge 13 3 Rounded.row3 (adjust 26 3 row3) 151921359 scale := by
  unfold Charge
  decide +kernel

theorem cost4 : Charge 13 4 Rounded.row4 (adjust 26 4 row4) 246620329 scale := by
  unfold Charge
  decide +kernel

theorem cost5 : Charge 13 5 Rounded.row5 (adjust 26 5 row5) 259529534 scale := by
  unfold Charge
  decide +kernel

theorem cost6 : Charge 13 6 Rounded.row6 (adjust 26 6 row6) 98910380 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 13 7 (Rounded.input.drop 7) [] 23406873 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 13 Rounded.input data 311 1000000 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 (includeRow cost3
    (includeRow cost4 (includeRow cost5 (includeRow cost6 last)))))))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 13 (311/1000000) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level13
