import Submission.QPowerData41_41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound42 : Nat := 10 ^ 1466

lemma powerDigits42_length : powerDigits42.length = 1765 := by decide
lemma powerDigits42_lt (x : Nat) (hx : x ∈ powerDigits42) :
    x < powerBound42 := by
  have hall : powerDigits42.all
      (fun y => decide (y < powerBound42)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix42 : Nat := 10 ^ 1680

set_option maxHeartbeats 0 in
theorem powerDigits42_kronecker :
    (Nat.ofDigits powerRadix42 powerDigits41 *
        Nat.ofDigits powerRadix42 powerDigits1) %
      powerRadix42 ^ 1765 =
        Nat.ofDigits powerRadix42 powerDigits42 := by
  decide

theorem powerDigits42_mul :
    padDigits 1765 (digitMul powerDigits41 powerDigits1) =
      powerDigits42 := by
  apply digitMul_eq_of_kronecker powerRadix42 1765
    powerBound41 powerBound1
  · norm_num [powerRadix42]
  · exact powerDigits41_length
  · exact powerDigits42_length
  · exact fun x hx => (powerDigits41_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound41, powerBound1, powerRadix42]
  · intro z hz; exact (powerDigits42_lt z hz).trans (by
      norm_num [powerBound42, powerRadix42])
  · exact powerDigits42_kronecker

end Submission.Helpers
