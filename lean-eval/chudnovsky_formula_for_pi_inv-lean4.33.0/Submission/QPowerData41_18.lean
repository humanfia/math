import Submission.QPowerData41_17

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound18 : Nat := 10 ^ 966

lemma powerDigits18_length : powerDigits18.length = 1765 := by decide
lemma powerDigits18_lt (x : Nat) (hx : x ∈ powerDigits18) :
    x < powerBound18 := by
  have hall : powerDigits18.all
      (fun y => decide (y < powerBound18)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix18 : Nat := 10 ^ 1170

set_option maxHeartbeats 0 in
theorem powerDigits18_kronecker :
    (Nat.ofDigits powerRadix18 powerDigits17 *
        Nat.ofDigits powerRadix18 powerDigits1) %
      powerRadix18 ^ 1765 =
        Nat.ofDigits powerRadix18 powerDigits18 := by
  decide

theorem powerDigits18_mul :
    padDigits 1765 (digitMul powerDigits17 powerDigits1) =
      powerDigits18 := by
  apply digitMul_eq_of_kronecker powerRadix18 1765
    powerBound17 powerBound1
  · norm_num [powerRadix18]
  · exact powerDigits17_length
  · exact powerDigits18_length
  · exact fun x hx => (powerDigits17_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound17, powerBound1, powerRadix18]
  · intro z hz; exact (powerDigits18_lt z hz).trans (by
      norm_num [powerBound18, powerRadix18])
  · exact powerDigits18_kronecker

end Submission.Helpers
