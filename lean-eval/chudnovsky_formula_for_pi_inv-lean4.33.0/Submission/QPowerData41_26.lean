import Submission.QPowerData41_25

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound26 : Nat := 10 ^ 1158

lemma powerDigits26_length : powerDigits26.length = 1765 := by decide
lemma powerDigits26_lt (x : Nat) (hx : x ∈ powerDigits26) :
    x < powerBound26 := by
  have hall : powerDigits26.all
      (fun y => decide (y < powerBound26)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix26 : Nat := 10 ^ 1367

set_option maxHeartbeats 0 in
theorem powerDigits26_kronecker :
    (Nat.ofDigits powerRadix26 powerDigits25 *
        Nat.ofDigits powerRadix26 powerDigits1) %
      powerRadix26 ^ 1765 =
        Nat.ofDigits powerRadix26 powerDigits26 := by
  decide

theorem powerDigits26_mul :
    padDigits 1765 (digitMul powerDigits25 powerDigits1) =
      powerDigits26 := by
  apply digitMul_eq_of_kronecker powerRadix26 1765
    powerBound25 powerBound1
  · norm_num [powerRadix26]
  · exact powerDigits25_length
  · exact powerDigits26_length
  · exact fun x hx => (powerDigits25_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound25, powerBound1, powerRadix26]
  · intro z hz; exact (powerDigits26_lt z hz).trans (by
      norm_num [powerBound26, powerRadix26])
  · exact powerDigits26_kronecker

end Submission.Helpers
