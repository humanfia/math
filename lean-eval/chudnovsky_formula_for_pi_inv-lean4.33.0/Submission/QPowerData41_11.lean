import Submission.QPowerData41_10

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound11 : Nat := 10 ^ 756

lemma powerDigits11_length : powerDigits11.length = 1765 := by decide
lemma powerDigits11_lt (x : Nat) (hx : x ∈ powerDigits11) :
    x < powerBound11 := by
  have hall : powerDigits11.all
      (fun y => decide (y < powerBound11)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix11 : Nat := 10 ^ 952

set_option maxHeartbeats 0 in
theorem powerDigits11_kronecker :
    (Nat.ofDigits powerRadix11 powerDigits10 *
        Nat.ofDigits powerRadix11 powerDigits1) %
      powerRadix11 ^ 1765 =
        Nat.ofDigits powerRadix11 powerDigits11 := by
  decide

theorem powerDigits11_mul :
    padDigits 1765 (digitMul powerDigits10 powerDigits1) =
      powerDigits11 := by
  apply digitMul_eq_of_kronecker powerRadix11 1765
    powerBound10 powerBound1
  · norm_num [powerRadix11]
  · exact powerDigits10_length
  · exact powerDigits11_length
  · exact fun x hx => (powerDigits10_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound10, powerBound1, powerRadix11]
  · intro z hz; exact (powerDigits11_lt z hz).trans (by
      norm_num [powerBound11, powerRadix11])
  · exact powerDigits11_kronecker

end Submission.Helpers
