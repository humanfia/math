import Submission.SingularModulus41DiagonalChunk02

namespace Submission.Helpers

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000 in
theorem phi41DenseDiagonal_coefficients_chunk03 (n : Nat)
    (hlo : 27 ≤ n) (hhi : n < 36) :
    phi41DenseDiagonalCoefficient n =
      phi41ArrayGet phi41DiagonalCoeffs n := by
  interval_cases n <;> decide

end Submission.Helpers
