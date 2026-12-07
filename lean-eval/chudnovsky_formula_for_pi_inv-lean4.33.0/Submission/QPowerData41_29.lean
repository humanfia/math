import Submission.QPowerData41_28

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound29 : Nat := 10 ^ 1222

lemma powerDigits29_length : powerDigits29.length = 1765 := by decide
lemma powerDigits29_lt (x : Nat) (hx : x ∈ powerDigits29) :
    x < powerBound29 := by
  have hall : powerDigits29.all
      (fun y => decide (y < powerBound29)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix29 : Nat := 10 ^ 1433

set_option maxHeartbeats 0 in
theorem powerDigits29_kronecker :
    (Nat.ofDigits powerRadix29 powerDigits28 *
        Nat.ofDigits powerRadix29 powerDigits1) %
      powerRadix29 ^ 1765 =
        Nat.ofDigits powerRadix29 powerDigits29 := by
  decide

theorem powerDigits29_mul :
    padDigits 1765 (digitMul powerDigits28 powerDigits1) =
      powerDigits29 := by
  apply digitMul_eq_of_kronecker powerRadix29 1765
    powerBound28 powerBound1
  · norm_num [powerRadix29]
  · exact powerDigits28_length
  · exact powerDigits29_length
  · exact fun x hx => (powerDigits28_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound28, powerBound1, powerRadix29]
  · intro z hz; exact (powerDigits29_lt z hz).trans (by
      norm_num [powerBound29, powerRadix29])
  · exact powerDigits29_kronecker

end Submission.Helpers
