import Submission.QPowerData41_40

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound41 : Nat := 10 ^ 1449

lemma powerDigits41_length : powerDigits41.length = 1765 := by decide
lemma powerDigits41_lt (x : Nat) (hx : x ∈ powerDigits41) :
    x < powerBound41 := by
  have hall : powerDigits41.all
      (fun y => decide (y < powerBound41)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix41 : Nat := 10 ^ 1662

set_option maxHeartbeats 0 in
theorem powerDigits41_kronecker :
    (Nat.ofDigits powerRadix41 powerDigits40 *
        Nat.ofDigits powerRadix41 powerDigits1) %
      powerRadix41 ^ 1765 =
        Nat.ofDigits powerRadix41 powerDigits41 := by
  decide

theorem powerDigits41_mul :
    padDigits 1765 (digitMul powerDigits40 powerDigits1) =
      powerDigits41 := by
  apply digitMul_eq_of_kronecker powerRadix41 1765
    powerBound40 powerBound1
  · norm_num [powerRadix41]
  · exact powerDigits40_length
  · exact powerDigits41_length
  · exact fun x hx => (powerDigits40_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound40, powerBound1, powerRadix41]
  · intro z hz; exact (powerDigits41_lt z hz).trans (by
      norm_num [powerBound41, powerRadix41])
  · exact powerDigits41_kronecker

end Submission.Helpers
