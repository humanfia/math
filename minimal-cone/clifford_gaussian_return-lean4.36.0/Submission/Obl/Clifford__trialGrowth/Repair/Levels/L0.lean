import Submission.Obl.Clifford__trialGrowth.Repair.Levels
import Submission.Obl.Clifford__trialGrowth.Rounded

/-! ## Degree 0 projection of the fixed table

The rows are rounded after exact orthogonal projection onto Laurent
coefficients of polynomials divisible by the required radial power.
Projection quality is checked directly against the input table.
-/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair.High.Level0

def row0 : List ℤ := [Int.ofNat 105]

def data : List (List ℤ) := [adjust 6 0 row0]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 24000000 in
theorem tested : validLevel 0 Rounded.input data 122 100 := by
  unfold validLevel
  decide +kernel

end Submission.Obl.Clifford__trialGrowth.Repair.High.Level0
