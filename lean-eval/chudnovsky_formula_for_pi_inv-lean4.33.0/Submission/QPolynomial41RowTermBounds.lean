import Submission.QPolynomial41Combinatorics

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

lemma phi41RowTerm_le (positive : Bool) (xDegree yDegree : Nat) {z : Nat}
    (hz : z ∈ digitShift (42 - xDegree)
      (digitScale (phi41CoeffPart positive xDegree yDegree)
        (powerDigitsAt xDegree))) :
    z ≤ phi41RowTermBound := by
  apply mem_digitShift_le _ hz
  intro u hu
  calc
    u ≤ phi41CoeffPart positive xDegree yDegree *
        powerCoefficientBound :=
      mem_digitScale_le
        (fun v hv => by
          simpa [powerCoefficientBound] using
            (powerDigitsAt_lt xDegree v hv).le) hu
    _ ≤ phi41CoefficientBound * powerCoefficientBound :=
      Nat.mul_le_mul_right powerCoefficientBound
        (phi41CoeffPart_lt positive xDegree yDegree).le
    _ = phi41RowTermBound := rfl

end Submission.Helpers
