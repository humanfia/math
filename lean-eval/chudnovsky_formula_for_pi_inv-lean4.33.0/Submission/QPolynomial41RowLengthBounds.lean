import Submission.QPolynomial41RowCoefficientBounds

namespace Submission.Helpers

set_option maxRecDepth 100000

lemma phi41RowDigits_length_le (positive : Bool) (yDegree : Nat) :
    (phi41RowDigits positive yDegree).length ≤ phi41RowLengthBound := by
  have h := fold_range_digitAdd_length_le 43 (42 + 1765)
    (fun xDegree => digitShift (42 - xDegree)
        (digitScale (phi41CoeffPart positive xDegree yDegree)
          (powerDigitsAt xDegree))) (by
      intro i _
      simp [digitShift, digitScale, powerDigitsAt_length])
  change ((Array.range 43).foldl (fun row xDegree =>
    digitAdd row (digitShift (42 - xDegree)
      (digitScale (phi41CoeffPart positive xDegree yDegree)
        (powerDigitsAt xDegree)))) []).length ≤ phi41RowLengthBound
  simpa only [phi41RowLengthBound] using h

end Submission.Helpers
