import Submission.QPowerData41_21

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound22 : Nat := 10 ^ 1067

lemma powerDigits22_length : powerDigits22.length = 1765 := by decide
lemma powerDigits22_lt (x : Nat) (hx : x ∈ powerDigits22) :
    x < powerBound22 := by
  have hall : powerDigits22.all
      (fun y => decide (y < powerBound22)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix22 : Nat := 10 ^ 1273

set_option maxHeartbeats 0 in
theorem powerDigits22_kronecker :
    (Nat.ofDigits powerRadix22 powerDigits21 *
        Nat.ofDigits powerRadix22 powerDigits1) %
      powerRadix22 ^ 1765 =
        Nat.ofDigits powerRadix22 powerDigits22 := by
  decide

theorem powerDigits22_mul :
    padDigits 1765 (digitMul powerDigits21 powerDigits1) =
      powerDigits22 := by
  apply digitMul_eq_of_kronecker powerRadix22 1765
    powerBound21 powerBound1
  · norm_num [powerRadix22]
  · exact powerDigits21_length
  · exact powerDigits22_length
  · exact fun x hx => (powerDigits21_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound21, powerBound1, powerRadix22]
  · intro z hz; exact (powerDigits22_lt z hz).trans (by
      norm_num [powerBound22, powerRadix22])
  · exact powerDigits22_kronecker

end Submission.Helpers
