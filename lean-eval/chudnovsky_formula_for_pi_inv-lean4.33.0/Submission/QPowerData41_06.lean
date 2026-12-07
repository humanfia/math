import Submission.QPowerData41_05

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound6 : Nat := 10 ^ 559

lemma powerDigits6_length : powerDigits6.length = 1765 := by decide
lemma powerDigits6_lt (x : Nat) (hx : x ∈ powerDigits6) :
    x < powerBound6 := by
  have hall : powerDigits6.all
      (fun y => decide (y < powerBound6)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix6 : Nat := 10 ^ 741

set_option maxHeartbeats 0 in
theorem powerDigits6_kronecker :
    (Nat.ofDigits powerRadix6 powerDigits5 *
        Nat.ofDigits powerRadix6 powerDigits1) %
      powerRadix6 ^ 1765 =
        Nat.ofDigits powerRadix6 powerDigits6 := by
  decide

theorem powerDigits6_mul :
    padDigits 1765 (digitMul powerDigits5 powerDigits1) =
      powerDigits6 := by
  apply digitMul_eq_of_kronecker powerRadix6 1765
    powerBound5 powerBound1
  · norm_num [powerRadix6]
  · exact powerDigits5_length
  · exact powerDigits6_length
  · exact fun x hx => (powerDigits5_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound5, powerBound1, powerRadix6]
  · intro z hz; exact (powerDigits6_lt z hz).trans (by
      norm_num [powerBound6, powerRadix6])
  · exact powerDigits6_kronecker

end Submission.Helpers
