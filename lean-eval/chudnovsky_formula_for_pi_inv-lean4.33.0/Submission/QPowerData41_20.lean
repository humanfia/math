import Submission.QPowerData41_19

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound20 : Nat := 10 ^ 1017

lemma powerDigits20_length : powerDigits20.length = 1765 := by decide
lemma powerDigits20_lt (x : Nat) (hx : x ∈ powerDigits20) :
    x < powerBound20 := by
  have hall : powerDigits20.all
      (fun y => decide (y < powerBound20)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix20 : Nat := 10 ^ 1223

set_option maxHeartbeats 0 in
theorem powerDigits20_kronecker :
    (Nat.ofDigits powerRadix20 powerDigits19 *
        Nat.ofDigits powerRadix20 powerDigits1) %
      powerRadix20 ^ 1765 =
        Nat.ofDigits powerRadix20 powerDigits20 := by
  decide

theorem powerDigits20_mul :
    padDigits 1765 (digitMul powerDigits19 powerDigits1) =
      powerDigits20 := by
  apply digitMul_eq_of_kronecker powerRadix20 1765
    powerBound19 powerBound1
  · norm_num [powerRadix20]
  · exact powerDigits19_length
  · exact powerDigits20_length
  · exact fun x hx => (powerDigits19_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound19, powerBound1, powerRadix20]
  · intro z hz; exact (powerDigits20_lt z hz).trans (by
      norm_num [powerBound20, powerRadix20])
  · exact powerDigits20_kronecker

end Submission.Helpers
