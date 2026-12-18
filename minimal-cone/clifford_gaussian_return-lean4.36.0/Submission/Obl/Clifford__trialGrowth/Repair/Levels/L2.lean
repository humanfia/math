import Submission.Obl.Clifford__trialGrowth.Repair.Levels
import Submission.Obl.Clifford__trialGrowth.Rounded

/-! ## Degree 2 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level2

def row0 : List ℤ := [Int.ofNat 3372, Int.negSucc 802, Int.ofNat 204]

def row1 : List ℤ := [Int.negSucc 72]

def data : List (List ℤ) := [adjust 11 0 row0,
  adjust 11 1 row1]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
theorem tested : validLevel 2 Rounded.input data 17 100 := by
  unfold validLevel
  decide +kernel

theorem estimate : NearTable Rounded.input 2 (17/100) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using near tested (by decide)

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level2
