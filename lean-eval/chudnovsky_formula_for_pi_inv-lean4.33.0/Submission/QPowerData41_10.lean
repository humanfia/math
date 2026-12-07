import Submission.QPowerData41_09

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound10 : Nat := 10 ^ 721

lemma powerDigits10_length : powerDigits10.length = 1765 := by decide
lemma powerDigits10_lt (x : Nat) (hx : x ∈ powerDigits10) :
    x < powerBound10 := by
  have hall : powerDigits10.all
      (fun y => decide (y < powerBound10)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix10 : Nat := 10 ^ 915

set_option maxHeartbeats 0 in
theorem powerDigits10_kronecker :
    (Nat.ofDigits powerRadix10 powerDigits9 *
        Nat.ofDigits powerRadix10 powerDigits1) %
      powerRadix10 ^ 1765 =
        Nat.ofDigits powerRadix10 powerDigits10 := by
  decide

theorem powerDigits10_mul :
    padDigits 1765 (digitMul powerDigits9 powerDigits1) =
      powerDigits10 := by
  apply digitMul_eq_of_kronecker powerRadix10 1765
    powerBound9 powerBound1
  · norm_num [powerRadix10]
  · exact powerDigits9_length
  · exact powerDigits10_length
  · exact fun x hx => (powerDigits9_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound9, powerBound1, powerRadix10]
  · intro z hz; exact (powerDigits10_lt z hz).trans (by
      norm_num [powerBound10, powerRadix10])
  · exact powerDigits10_kronecker

end Submission.Helpers
