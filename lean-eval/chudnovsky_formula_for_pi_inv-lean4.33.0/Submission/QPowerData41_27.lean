import Submission.QPowerData41_26

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound27 : Nat := 10 ^ 1180

lemma powerDigits27_length : powerDigits27.length = 1765 := by decide
lemma powerDigits27_lt (x : Nat) (hx : x ∈ powerDigits27) :
    x < powerBound27 := by
  have hall : powerDigits27.all
      (fun y => decide (y < powerBound27)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix27 : Nat := 10 ^ 1389

set_option maxHeartbeats 0 in
theorem powerDigits27_kronecker :
    (Nat.ofDigits powerRadix27 powerDigits26 *
        Nat.ofDigits powerRadix27 powerDigits1) %
      powerRadix27 ^ 1765 =
        Nat.ofDigits powerRadix27 powerDigits27 := by
  decide

theorem powerDigits27_mul :
    padDigits 1765 (digitMul powerDigits26 powerDigits1) =
      powerDigits27 := by
  apply digitMul_eq_of_kronecker powerRadix27 1765
    powerBound26 powerBound1
  · norm_num [powerRadix27]
  · exact powerDigits26_length
  · exact powerDigits27_length
  · exact fun x hx => (powerDigits26_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound26, powerBound1, powerRadix27]
  · intro z hz; exact (powerDigits27_lt z hz).trans (by
      norm_num [powerBound27, powerRadix27])
  · exact powerDigits27_kronecker

end Submission.Helpers
