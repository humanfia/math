import Submission.QPowerData41_36

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound37 : Nat := 10 ^ 1378

lemma powerDigits37_length : powerDigits37.length = 1765 := by decide
lemma powerDigits37_lt (x : Nat) (hx : x ∈ powerDigits37) :
    x < powerBound37 := by
  have hall : powerDigits37.all
      (fun y => decide (y < powerBound37)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix37 : Nat := 10 ^ 1590

set_option maxHeartbeats 0 in
theorem powerDigits37_kronecker :
    (Nat.ofDigits powerRadix37 powerDigits36 *
        Nat.ofDigits powerRadix37 powerDigits1) %
      powerRadix37 ^ 1765 =
        Nat.ofDigits powerRadix37 powerDigits37 := by
  decide

theorem powerDigits37_mul :
    padDigits 1765 (digitMul powerDigits36 powerDigits1) =
      powerDigits37 := by
  apply digitMul_eq_of_kronecker powerRadix37 1765
    powerBound36 powerBound1
  · norm_num [powerRadix37]
  · exact powerDigits36_length
  · exact powerDigits37_length
  · exact fun x hx => (powerDigits36_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound36, powerBound1, powerRadix37]
  · intro z hz; exact (powerDigits37_lt z hz).trans (by
      norm_num [powerBound37, powerRadix37])
  · exact powerDigits37_kronecker

end Submission.Helpers
