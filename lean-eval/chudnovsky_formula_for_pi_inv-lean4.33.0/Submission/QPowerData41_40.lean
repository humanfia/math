import Submission.QPowerData41_39

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound40 : Nat := 10 ^ 1431

lemma powerDigits40_length : powerDigits40.length = 1765 := by decide
lemma powerDigits40_lt (x : Nat) (hx : x ∈ powerDigits40) :
    x < powerBound40 := by
  have hall : powerDigits40.all
      (fun y => decide (y < powerBound40)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix40 : Nat := 10 ^ 1645

set_option maxHeartbeats 0 in
theorem powerDigits40_kronecker :
    (Nat.ofDigits powerRadix40 powerDigits39 *
        Nat.ofDigits powerRadix40 powerDigits1) %
      powerRadix40 ^ 1765 =
        Nat.ofDigits powerRadix40 powerDigits40 := by
  decide

theorem powerDigits40_mul :
    padDigits 1765 (digitMul powerDigits39 powerDigits1) =
      powerDigits40 := by
  apply digitMul_eq_of_kronecker powerRadix40 1765
    powerBound39 powerBound1
  · norm_num [powerRadix40]
  · exact powerDigits39_length
  · exact powerDigits40_length
  · exact fun x hx => (powerDigits39_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound39, powerBound1, powerRadix40]
  · intro z hz; exact (powerDigits40_lt z hz).trans (by
      norm_num [powerBound40, powerRadix40])
  · exact powerDigits40_kronecker

end Submission.Helpers
