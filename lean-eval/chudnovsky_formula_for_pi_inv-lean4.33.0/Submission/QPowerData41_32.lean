import Submission.QPowerData41_31

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound32 : Nat := 10 ^ 1283

lemma powerDigits32_length : powerDigits32.length = 1765 := by decide
lemma powerDigits32_lt (x : Nat) (hx : x ∈ powerDigits32) :
    x < powerBound32 := by
  have hall : powerDigits32.all
      (fun y => decide (y < powerBound32)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix32 : Nat := 10 ^ 1494

set_option maxHeartbeats 0 in
theorem powerDigits32_kronecker :
    (Nat.ofDigits powerRadix32 powerDigits31 *
        Nat.ofDigits powerRadix32 powerDigits1) %
      powerRadix32 ^ 1765 =
        Nat.ofDigits powerRadix32 powerDigits32 := by
  decide

theorem powerDigits32_mul :
    padDigits 1765 (digitMul powerDigits31 powerDigits1) =
      powerDigits32 := by
  apply digitMul_eq_of_kronecker powerRadix32 1765
    powerBound31 powerBound1
  · norm_num [powerRadix32]
  · exact powerDigits31_length
  · exact powerDigits32_length
  · exact fun x hx => (powerDigits31_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound31, powerBound1, powerRadix32]
  · intro z hz; exact (powerDigits32_lt z hz).trans (by
      norm_num [powerBound32, powerRadix32])
  · exact powerDigits32_kronecker

end Submission.Helpers
