import Submission.QPowerData41_30

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound31 : Nat := 10 ^ 1263

lemma powerDigits31_length : powerDigits31.length = 1765 := by decide
lemma powerDigits31_lt (x : Nat) (hx : x ∈ powerDigits31) :
    x < powerBound31 := by
  have hall : powerDigits31.all
      (fun y => decide (y < powerBound31)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix31 : Nat := 10 ^ 1474

set_option maxHeartbeats 0 in
theorem powerDigits31_kronecker :
    (Nat.ofDigits powerRadix31 powerDigits30 *
        Nat.ofDigits powerRadix31 powerDigits1) %
      powerRadix31 ^ 1765 =
        Nat.ofDigits powerRadix31 powerDigits31 := by
  decide

theorem powerDigits31_mul :
    padDigits 1765 (digitMul powerDigits30 powerDigits1) =
      powerDigits31 := by
  apply digitMul_eq_of_kronecker powerRadix31 1765
    powerBound30 powerBound1
  · norm_num [powerRadix31]
  · exact powerDigits30_length
  · exact powerDigits31_length
  · exact fun x hx => (powerDigits30_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound30, powerBound1, powerRadix31]
  · intro z hz; exact (powerDigits31_lt z hz).trans (by
      norm_num [powerBound31, powerRadix31])
  · exact powerDigits31_kronecker

end Submission.Helpers
