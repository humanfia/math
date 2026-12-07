import Submission.QPowerData41_14

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound15 : Nat := 10 ^ 882

lemma powerDigits15_length : powerDigits15.length = 1765 := by decide
lemma powerDigits15_lt (x : Nat) (hx : x ∈ powerDigits15) :
    x < powerBound15 := by
  have hall : powerDigits15.all
      (fun y => decide (y < powerBound15)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix15 : Nat := 10 ^ 1083

set_option maxHeartbeats 0 in
theorem powerDigits15_kronecker :
    (Nat.ofDigits powerRadix15 powerDigits14 *
        Nat.ofDigits powerRadix15 powerDigits1) %
      powerRadix15 ^ 1765 =
        Nat.ofDigits powerRadix15 powerDigits15 := by
  decide

theorem powerDigits15_mul :
    padDigits 1765 (digitMul powerDigits14 powerDigits1) =
      powerDigits15 := by
  apply digitMul_eq_of_kronecker powerRadix15 1765
    powerBound14 powerBound1
  · norm_num [powerRadix15]
  · exact powerDigits14_length
  · exact powerDigits15_length
  · exact fun x hx => (powerDigits14_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound14, powerBound1, powerRadix15]
  · intro z hz; exact (powerDigits15_lt z hz).trans (by
      norm_num [powerBound15, powerRadix15])
  · exact powerDigits15_kronecker

end Submission.Helpers
