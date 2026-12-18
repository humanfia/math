import Submission.Obl.Clifford__trialGrowth.Arrays
import Submission.Obl.Clifford__trialGrowth.Mass

/-! ## Integer tests for the compatible Chebyshev coefficients -/
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Repair
open Series Tensor Pack

def fitsDegree (n : ℕ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | j, q::Q => (q.isEmpty || decide (2*j+q.length ≤ n+1)) && fitsDegree n (j+1) Q

end Submission.Obl.Clifford__trialGrowth.Repair
