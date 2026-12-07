import Submission.QPowerData41_35

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound36 : Nat := 10 ^ 1359

lemma powerDigits36_length : powerDigits36.length = 1765 := by decide
lemma powerDigits36_lt (x : Nat) (hx : x ∈ powerDigits36) :
    x < powerBound36 := by
  have hall : powerDigits36.all
      (fun y => decide (y < powerBound36)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix36 : Nat := 10 ^ 1572

set_option maxHeartbeats 0 in
theorem powerDigits36_kronecker :
    (Nat.ofDigits powerRadix36 powerDigits35 *
        Nat.ofDigits powerRadix36 powerDigits1) %
      powerRadix36 ^ 1765 =
        Nat.ofDigits powerRadix36 powerDigits36 := by
  decide

theorem powerDigits36_mul :
    padDigits 1765 (digitMul powerDigits35 powerDigits1) =
      powerDigits36 := by
  apply digitMul_eq_of_kronecker powerRadix36 1765
    powerBound35 powerBound1
  · norm_num [powerRadix36]
  · exact powerDigits35_length
  · exact powerDigits36_length
  · exact fun x hx => (powerDigits35_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound35, powerBound1, powerRadix36]
  · intro z hz; exact (powerDigits36_lt z hz).trans (by
      norm_num [powerBound36, powerRadix36])
  · exact powerDigits36_kronecker

end Submission.Helpers
