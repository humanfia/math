import Submission.QPolynomial41RowBounds

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

lemma phi41PrincipalDigits_le (positive : Bool) {z : Nat}
    (hz : z ∈ phi41PrincipalDigits positive) :
    z ≤ phi41PrincipalCoefficientBound := by
  have h : z ≤ 43 * phi41PrincipalTermBound := fold_range_digitAdd_le
    43 phi41PrincipalTermBound (fun yDegree =>
      digitShift (1722 - 41 * yDegree)
        (digitMul (phi41RowDigits positive yDegree)
          (digitExpand 41 (powerDigitsAt yDegree)))) (by
      intro i _ u hu
      have hterm : ∀ u ∈ digitShift (1722 - 41 * i)
          (digitMul (phi41RowDigits positive i)
            (digitExpand 41 (powerDigitsAt i))),
          u ≤ phi41PrincipalTermBound := by
        intro u hu
        apply (mem_digitShift_le (a := phi41PrincipalTermBound) ?_ hu)
        intro v hv
        have hmul := mem_digitMul_le
          (fun r hr => phi41RowDigits_le positive i hr)
          (fun p hp => mem_digitExpand_le
            (fun q hq => by
              simpa [powerCoefficientBound] using
                (powerDigitsAt_lt i q hq).le) hp) hv
        have hlength := phi41RowDigits_length_le positive i
        calc
          v ≤ (phi41RowDigits positive i).length *
              phi41RowCoefficientBound * powerCoefficientBound := hmul
          _ ≤ phi41RowLengthBound * phi41RowCoefficientBound *
              powerCoefficientBound :=
            Nat.mul_le_mul_right powerCoefficientBound
              (Nat.mul_le_mul_right phi41RowCoefficientBound hlength)
          _ = phi41PrincipalTermBound := rfl
      exact hterm u hu) (by
      change z ∈ (Array.range 43).foldl (fun total yDegree =>
        digitAdd total (digitShift (1722 - 41 * yDegree)
          (digitMul (phi41RowDigits positive yDegree)
            (digitExpand 41 (powerDigitsAt yDegree))))) [] at hz
      exact hz)
  simpa only [phi41PrincipalCoefficientBound] using h

end Submission.Helpers
