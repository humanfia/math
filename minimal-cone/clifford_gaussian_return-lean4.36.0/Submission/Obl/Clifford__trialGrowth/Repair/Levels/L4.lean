import Submission.Obl.Clifford__trialGrowth.Repair.Charges
import Submission.Obl.Clifford__trialGrowth.Rounded
import Submission.Obl.Clifford__trialGrowth.Repair.Levels.L0

/-! ## Degree 4 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level4

def row0 : List ℤ := [Int.ofNat 53947, Int.negSucc 12847, Int.ofNat 3263,
  Int.negSucc 753, Int.ofNat 181]

def row1 : List ℤ := [Int.negSucc 8434, Int.ofNat 5349, Int.negSucc 1623]

def row2 : List ℤ := [Int.negSucc 67]

def data : List (List ℤ) := [adjust 15 0 row0,
  adjust 15 1 row1,
  adjust 15 2 row2]

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

def scale : ℕ := 100000000000

theorem cost0 : Charge 4 0 Rounded.row0 (adjust 15 0 row0) 336932939 scale := by
  unfold Charge
  decide +kernel

theorem cost1 : Charge 4 1 Rounded.row1 (adjust 15 1 row1) 4489185666 scale := by
  unfold Charge
  decide +kernel

theorem cost2 : Charge 4 2 Rounded.row2 (adjust 15 2 row2) 535887615 scale := by
  unfold Charge
  decide +kernel

theorem last : Subtotal 4 3 (Rounded.input.drop 3) [] 191948571 scale :=
  tailRows _ (by decide +kernel)

theorem tested : validLevel 4 Rounded.input data 139 2500 := by
  have h := (includeRow cost0 (includeRow cost1 (includeRow cost2 last)))
  exact finishRows h (by decide) (by decide +kernel)

theorem estimate : NearTable Rounded.input 4 (139/2500) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level4
