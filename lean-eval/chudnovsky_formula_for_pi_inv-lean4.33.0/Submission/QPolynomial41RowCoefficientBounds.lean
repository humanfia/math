import Submission.QPolynomial41RowTermBounds

namespace Submission.Helpers

set_option maxRecDepth 100000

lemma phi41RowDigits_le (positive : Bool) (yDegree : Nat) {z : Nat}
    (hz : z ∈ phi41RowDigits positive yDegree) :
    z ≤ phi41RowCoefficientBound := by
  have h : z ≤ 43 * phi41RowTermBound := fold_range_digitAdd_le
    43 phi41RowTermBound (fun xDegree =>
      digitShift (42 - xDegree)
        (digitScale (phi41CoeffPart positive xDegree yDegree)
          (powerDigitsAt xDegree))) (by
      intro i _ u hu
      exact phi41RowTerm_le positive i yDegree hu) (by
      change z ∈ (Array.range 43).foldl (fun row xDegree =>
      digitAdd row (digitShift (42 - xDegree)
        (digitScale (phi41CoeffPart positive xDegree yDegree)
          (powerDigitsAt xDegree)))) [] at hz
      exact hz)
  simpa only [phi41RowCoefficientBound] using h

end Submission.Helpers
