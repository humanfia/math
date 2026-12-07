import Submission.QPowerData41_11

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound12 : Nat := 10 ^ 790

lemma powerDigits12_length : powerDigits12.length = 1765 := by decide
lemma powerDigits12_lt (x : Nat) (hx : x ∈ powerDigits12) :
    x < powerBound12 := by
  have hall : powerDigits12.all
      (fun y => decide (y < powerBound12)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix12 : Nat := 10 ^ 987

set_option maxHeartbeats 0 in
theorem powerDigits12_kronecker :
    (Nat.ofDigits powerRadix12 powerDigits11 *
        Nat.ofDigits powerRadix12 powerDigits1) %
      powerRadix12 ^ 1765 =
        Nat.ofDigits powerRadix12 powerDigits12 := by
  decide

theorem powerDigits12_mul :
    padDigits 1765 (digitMul powerDigits11 powerDigits1) =
      powerDigits12 := by
  apply digitMul_eq_of_kronecker powerRadix12 1765
    powerBound11 powerBound1
  · norm_num [powerRadix12]
  · exact powerDigits11_length
  · exact powerDigits12_length
  · exact fun x hx => (powerDigits11_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound11, powerBound1, powerRadix12]
  · intro z hz; exact (powerDigits12_lt z hz).trans (by
      norm_num [powerBound12, powerRadix12])
  · exact powerDigits12_kronecker

end Submission.Helpers
