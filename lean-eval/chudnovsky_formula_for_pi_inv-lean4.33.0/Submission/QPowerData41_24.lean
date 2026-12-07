import Submission.QPowerData41_23

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound24 : Nat := 10 ^ 1114

lemma powerDigits24_length : powerDigits24.length = 1765 := by decide
lemma powerDigits24_lt (x : Nat) (hx : x ∈ powerDigits24) :
    x < powerBound24 := by
  have hall : powerDigits24.all
      (fun y => decide (y < powerBound24)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix24 : Nat := 10 ^ 1321

set_option maxHeartbeats 0 in
theorem powerDigits24_kronecker :
    (Nat.ofDigits powerRadix24 powerDigits23 *
        Nat.ofDigits powerRadix24 powerDigits1) %
      powerRadix24 ^ 1765 =
        Nat.ofDigits powerRadix24 powerDigits24 := by
  decide

theorem powerDigits24_mul :
    padDigits 1765 (digitMul powerDigits23 powerDigits1) =
      powerDigits24 := by
  apply digitMul_eq_of_kronecker powerRadix24 1765
    powerBound23 powerBound1
  · norm_num [powerRadix24]
  · exact powerDigits23_length
  · exact powerDigits24_length
  · exact fun x hx => (powerDigits23_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound23, powerBound1, powerRadix24]
  · intro z hz; exact (powerDigits24_lt z hz).trans (by
      norm_num [powerBound24, powerRadix24])
  · exact powerDigits24_kronecker

end Submission.Helpers
