import Submission.QPowerData41_13

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound14 : Nat := 10 ^ 852

lemma powerDigits14_length : powerDigits14.length = 1765 := by decide
lemma powerDigits14_lt (x : Nat) (hx : x ∈ powerDigits14) :
    x < powerBound14 := by
  have hall : powerDigits14.all
      (fun y => decide (y < powerBound14)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix14 : Nat := 10 ^ 1053

set_option maxHeartbeats 0 in
theorem powerDigits14_kronecker :
    (Nat.ofDigits powerRadix14 powerDigits13 *
        Nat.ofDigits powerRadix14 powerDigits1) %
      powerRadix14 ^ 1765 =
        Nat.ofDigits powerRadix14 powerDigits14 := by
  decide

theorem powerDigits14_mul :
    padDigits 1765 (digitMul powerDigits13 powerDigits1) =
      powerDigits14 := by
  apply digitMul_eq_of_kronecker powerRadix14 1765
    powerBound13 powerBound1
  · norm_num [powerRadix14]
  · exact powerDigits13_length
  · exact powerDigits14_length
  · exact fun x hx => (powerDigits13_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound13, powerBound1, powerRadix14]
  · intro z hz; exact (powerDigits14_lt z hz).trans (by
      norm_num [powerBound14, powerRadix14])
  · exact powerDigits14_kronecker

end Submission.Helpers
