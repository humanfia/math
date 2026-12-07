import Submission.QPolynomial41Bounds

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

lemma phi41CoefficientBound_lt :
    phi41CoefficientBound < 10 ^ 610 := by
  norm_num [phi41CoefficientBound]

lemma phi41RowTermBound_lt :
    phi41RowTermBound < 10 ^ 2077 := by
  rw [phi41RowTermBound, powerCoefficientBound]
  calc
    phi41CoefficientBound * 10 ^ 1467 <
        10 ^ 610 * 10 ^ 1467 :=
      Nat.mul_lt_mul_of_pos_right phi41CoefficientBound_lt (by positivity)
    _ = 10 ^ 2077 := by rw [← pow_add]

lemma phi41RowCoefficientBound_lt :
    phi41RowCoefficientBound < 10 ^ 2079 := by
  rw [phi41RowCoefficientBound]
  calc
    43 * phi41RowTermBound < 43 * 10 ^ 2077 :=
      Nat.mul_lt_mul_of_pos_left phi41RowTermBound_lt (by norm_num)
    _ < 10 ^ 2079 := by norm_num

lemma phi41RowLengthBound_lt :
    phi41RowLengthBound < 10 ^ 5 := by
  norm_num [phi41RowLengthBound]

lemma phi41PrincipalTermBound_lt :
    phi41PrincipalTermBound < 10 ^ 3551 := by
  have hrowLengthPos : 0 < phi41RowLengthBound := by
    norm_num [phi41RowLengthBound]
  rw [phi41PrincipalTermBound, powerCoefficientBound]
  calc
    phi41RowLengthBound * phi41RowCoefficientBound * 10 ^ 1467 <
        phi41RowLengthBound * 10 ^ 2079 * 10 ^ 1467 :=
      Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left phi41RowCoefficientBound_lt
          hrowLengthPos)
        (by positivity)
    _ ≤ 10 ^ 5 * 10 ^ 2079 * 10 ^ 1467 :=
      Nat.mul_le_mul_right (10 ^ 1467)
        (Nat.mul_le_mul_right (10 ^ 2079)
          phi41RowLengthBound_lt.le)
    _ = 10 ^ 3551 := by
      rw [← pow_add, ← pow_add]

lemma phi41PrincipalCoefficientBound_lt :
    phi41PrincipalCoefficientBound < 10 ^ 3553 := by
  rw [phi41PrincipalCoefficientBound]
  calc
    43 * phi41PrincipalTermBound < 43 * 10 ^ 3551 :=
      Nat.mul_lt_mul_of_pos_left phi41PrincipalTermBound_lt (by norm_num)
    _ < 10 ^ 3553 := by norm_num

lemma phi41PrincipalDigits_lt_explicit_base (positive : Bool) {z : Nat}
    (hz : z ∈ phi41PrincipalDigits positive) :
    z < 10 ^ 3560 := by
  calc
    z < phi41PrincipalCoefficientBound + 1 :=
      phi41PrincipalDigits_lt_base positive hz
    _ ≤ 10 ^ 3553 := Nat.succ_le_iff.mpr
      phi41PrincipalCoefficientBound_lt
    _ < 10 ^ 3560 := by norm_num

end Submission.Helpers
