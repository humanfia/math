import Submission.QPowerData41_20

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound21 : Nat := 10 ^ 1042

lemma powerDigits21_length : powerDigits21.length = 1765 := by decide
lemma powerDigits21_lt (x : Nat) (hx : x ∈ powerDigits21) :
    x < powerBound21 := by
  have hall : powerDigits21.all
      (fun y => decide (y < powerBound21)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix21 : Nat := 10 ^ 1248

set_option maxHeartbeats 0 in
theorem powerDigits21_kronecker :
    (Nat.ofDigits powerRadix21 powerDigits20 *
        Nat.ofDigits powerRadix21 powerDigits1) %
      powerRadix21 ^ 1765 =
        Nat.ofDigits powerRadix21 powerDigits21 := by
  decide

theorem powerDigits21_mul :
    padDigits 1765 (digitMul powerDigits20 powerDigits1) =
      powerDigits21 := by
  apply digitMul_eq_of_kronecker powerRadix21 1765
    powerBound20 powerBound1
  · norm_num [powerRadix21]
  · exact powerDigits20_length
  · exact powerDigits21_length
  · exact fun x hx => (powerDigits20_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound20, powerBound1, powerRadix21]
  · intro z hz; exact (powerDigits21_lt z hz).trans (by
      norm_num [powerBound21, powerRadix21])
  · exact powerDigits21_kronecker

end Submission.Helpers
