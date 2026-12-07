import Submission.QPowerData41_38

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound39 : Nat := 10 ^ 1414

lemma powerDigits39_length : powerDigits39.length = 1765 := by decide
lemma powerDigits39_lt (x : Nat) (hx : x ∈ powerDigits39) :
    x < powerBound39 := by
  have hall : powerDigits39.all
      (fun y => decide (y < powerBound39)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix39 : Nat := 10 ^ 1627

set_option maxHeartbeats 0 in
theorem powerDigits39_kronecker :
    (Nat.ofDigits powerRadix39 powerDigits38 *
        Nat.ofDigits powerRadix39 powerDigits1) %
      powerRadix39 ^ 1765 =
        Nat.ofDigits powerRadix39 powerDigits39 := by
  decide

theorem powerDigits39_mul :
    padDigits 1765 (digitMul powerDigits38 powerDigits1) =
      powerDigits39 := by
  apply digitMul_eq_of_kronecker powerRadix39 1765
    powerBound38 powerBound1
  · norm_num [powerRadix39]
  · exact powerDigits38_length
  · exact powerDigits39_length
  · exact fun x hx => (powerDigits38_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound38, powerBound1, powerRadix39]
  · intro z hz; exact (powerDigits39_lt z hz).trans (by
      norm_num [powerBound39, powerRadix39])
  · exact powerDigits39_kronecker

end Submission.Helpers
