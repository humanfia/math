import Submission.QPowerData41_18

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound19 : Nat := 10 ^ 992

lemma powerDigits19_length : powerDigits19.length = 1765 := by decide
lemma powerDigits19_lt (x : Nat) (hx : x ∈ powerDigits19) :
    x < powerBound19 := by
  have hall : powerDigits19.all
      (fun y => decide (y < powerBound19)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix19 : Nat := 10 ^ 1197

set_option maxHeartbeats 0 in
theorem powerDigits19_kronecker :
    (Nat.ofDigits powerRadix19 powerDigits18 *
        Nat.ofDigits powerRadix19 powerDigits1) %
      powerRadix19 ^ 1765 =
        Nat.ofDigits powerRadix19 powerDigits19 := by
  decide

theorem powerDigits19_mul :
    padDigits 1765 (digitMul powerDigits18 powerDigits1) =
      powerDigits19 := by
  apply digitMul_eq_of_kronecker powerRadix19 1765
    powerBound18 powerBound1
  · norm_num [powerRadix19]
  · exact powerDigits18_length
  · exact powerDigits19_length
  · exact fun x hx => (powerDigits18_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound18, powerBound1, powerRadix19]
  · intro z hz; exact (powerDigits19_lt z hz).trans (by
      norm_num [powerBound19, powerRadix19])
  · exact powerDigits19_kronecker

end Submission.Helpers
