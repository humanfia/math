import Submission.QPowerData41_04

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound5 : Nat := 10 ^ 510

lemma powerDigits5_length : powerDigits5.length = 1765 := by decide
lemma powerDigits5_lt (x : Nat) (hx : x ∈ powerDigits5) :
    x < powerBound5 := by
  have hall : powerDigits5.all
      (fun y => decide (y < powerBound5)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix5 : Nat := 10 ^ 687

set_option maxHeartbeats 0 in
theorem powerDigits5_kronecker :
    (Nat.ofDigits powerRadix5 powerDigits4 *
        Nat.ofDigits powerRadix5 powerDigits1) %
      powerRadix5 ^ 1765 =
        Nat.ofDigits powerRadix5 powerDigits5 := by
  decide

theorem powerDigits5_mul :
    padDigits 1765 (digitMul powerDigits4 powerDigits1) =
      powerDigits5 := by
  apply digitMul_eq_of_kronecker powerRadix5 1765
    powerBound4 powerBound1
  · norm_num [powerRadix5]
  · exact powerDigits4_length
  · exact powerDigits5_length
  · exact fun x hx => (powerDigits4_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound4, powerBound1, powerRadix5]
  · intro z hz; exact (powerDigits5_lt z hz).trans (by
      norm_num [powerBound5, powerRadix5])
  · exact powerDigits5_kronecker

end Submission.Helpers
