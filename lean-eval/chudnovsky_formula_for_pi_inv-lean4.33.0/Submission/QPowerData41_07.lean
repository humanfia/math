import Submission.QPowerData41_06

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound7 : Nat := 10 ^ 603

lemma powerDigits7_length : powerDigits7.length = 1765 := by decide
lemma powerDigits7_lt (x : Nat) (hx : x ∈ powerDigits7) :
    x < powerBound7 := by
  have hall : powerDigits7.all
      (fun y => decide (y < powerBound7)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix7 : Nat := 10 ^ 790

set_option maxHeartbeats 0 in
theorem powerDigits7_kronecker :
    (Nat.ofDigits powerRadix7 powerDigits6 *
        Nat.ofDigits powerRadix7 powerDigits1) %
      powerRadix7 ^ 1765 =
        Nat.ofDigits powerRadix7 powerDigits7 := by
  decide

theorem powerDigits7_mul :
    padDigits 1765 (digitMul powerDigits6 powerDigits1) =
      powerDigits7 := by
  apply digitMul_eq_of_kronecker powerRadix7 1765
    powerBound6 powerBound1
  · norm_num [powerRadix7]
  · exact powerDigits6_length
  · exact powerDigits7_length
  · exact fun x hx => (powerDigits6_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound6, powerBound1, powerRadix7]
  · intro z hz; exact (powerDigits7_lt z hz).trans (by
      norm_num [powerBound7, powerRadix7])
  · exact powerDigits7_kronecker

end Submission.Helpers
