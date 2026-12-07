import Submission.QPowerData41_02

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound3 : Nat := 10 ^ 395

lemma powerDigits3_length : powerDigits3.length = 1765 := by decide
lemma powerDigits3_lt (x : Nat) (hx : x ∈ powerDigits3) :
    x < powerBound3 := by
  have hall : powerDigits3.all
      (fun y => decide (y < powerBound3)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix3 : Nat := 10 ^ 553

set_option maxHeartbeats 0 in
theorem powerDigits3_kronecker :
    (Nat.ofDigits powerRadix3 powerDigits2 *
        Nat.ofDigits powerRadix3 powerDigits1) %
      powerRadix3 ^ 1765 =
        Nat.ofDigits powerRadix3 powerDigits3 := by
  decide

theorem powerDigits3_mul :
    padDigits 1765 (digitMul powerDigits2 powerDigits1) =
      powerDigits3 := by
  apply digitMul_eq_of_kronecker powerRadix3 1765
    powerBound2 powerBound1
  · norm_num [powerRadix3]
  · exact powerDigits2_length
  · exact powerDigits3_length
  · exact fun x hx => (powerDigits2_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound2, powerBound1, powerRadix3]
  · intro z hz; exact (powerDigits3_lt z hz).trans (by
      norm_num [powerBound3, powerRadix3])
  · exact powerDigits3_kronecker

end Submission.Helpers
