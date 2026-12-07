import Submission.SingularModulus41DiagonalChunk01

namespace Submission.Helpers

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000 in
theorem phi41DenseDiagonal_coefficients_chunk02 (n : Nat)
    (hlo : 18 ≤ n) (hhi : n < 27) :
    phi41DenseDiagonalCoefficient n =
      phi41ArrayGet phi41DiagonalCoeffs n := by
  interval_cases n <;> decide

end Submission.Helpers
