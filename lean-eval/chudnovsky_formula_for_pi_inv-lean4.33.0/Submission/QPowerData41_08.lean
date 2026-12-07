import Submission.QPowerData41_07

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound8 : Nat := 10 ^ 645

lemma powerDigits8_length : powerDigits8.length = 1765 := by decide
lemma powerDigits8_lt (x : Nat) (hx : x ∈ powerDigits8) :
    x < powerBound8 := by
  have hall : powerDigits8.all
      (fun y => decide (y < powerBound8)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix8 : Nat := 10 ^ 834

set_option maxHeartbeats 0 in
theorem powerDigits8_kronecker :
    (Nat.ofDigits powerRadix8 powerDigits7 *
        Nat.ofDigits powerRadix8 powerDigits1) %
      powerRadix8 ^ 1765 =
        Nat.ofDigits powerRadix8 powerDigits8 := by
  decide

theorem powerDigits8_mul :
    padDigits 1765 (digitMul powerDigits7 powerDigits1) =
      powerDigits8 := by
  apply digitMul_eq_of_kronecker powerRadix8 1765
    powerBound7 powerBound1
  · norm_num [powerRadix8]
  · exact powerDigits7_length
  · exact powerDigits8_length
  · exact fun x hx => (powerDigits7_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound7, powerBound1, powerRadix8]
  · intro z hz; exact (powerDigits8_lt z hz).trans (by
      norm_num [powerBound8, powerRadix8])
  · exact powerDigits8_kronecker

end Submission.Helpers
