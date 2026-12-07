import Submission.QPowerData41_12

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound13 : Nat := 10 ^ 822

lemma powerDigits13_length : powerDigits13.length = 1765 := by decide
lemma powerDigits13_lt (x : Nat) (hx : x ∈ powerDigits13) :
    x < powerBound13 := by
  have hall : powerDigits13.all
      (fun y => decide (y < powerBound13)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix13 : Nat := 10 ^ 1021

set_option maxHeartbeats 0 in
theorem powerDigits13_kronecker :
    (Nat.ofDigits powerRadix13 powerDigits12 *
        Nat.ofDigits powerRadix13 powerDigits1) %
      powerRadix13 ^ 1765 =
        Nat.ofDigits powerRadix13 powerDigits13 := by
  decide

theorem powerDigits13_mul :
    padDigits 1765 (digitMul powerDigits12 powerDigits1) =
      powerDigits13 := by
  apply digitMul_eq_of_kronecker powerRadix13 1765
    powerBound12 powerBound1
  · norm_num [powerRadix13]
  · exact powerDigits12_length
  · exact powerDigits13_length
  · exact fun x hx => (powerDigits12_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound12, powerBound1, powerRadix13]
  · intro z hz; exact (powerDigits13_lt z hz).trans (by
      norm_num [powerBound13, powerRadix13])
  · exact powerDigits13_kronecker

end Submission.Helpers
