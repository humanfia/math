import Submission.QPowerData41_15

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound16 : Nat := 10 ^ 911

lemma powerDigits16_length : powerDigits16.length = 1765 := by decide
lemma powerDigits16_lt (x : Nat) (hx : x ∈ powerDigits16) :
    x < powerBound16 := by
  have hall : powerDigits16.all
      (fun y => decide (y < powerBound16)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix16 : Nat := 10 ^ 1113

set_option maxHeartbeats 0 in
theorem powerDigits16_kronecker :
    (Nat.ofDigits powerRadix16 powerDigits15 *
        Nat.ofDigits powerRadix16 powerDigits1) %
      powerRadix16 ^ 1765 =
        Nat.ofDigits powerRadix16 powerDigits16 := by
  decide

theorem powerDigits16_mul :
    padDigits 1765 (digitMul powerDigits15 powerDigits1) =
      powerDigits16 := by
  apply digitMul_eq_of_kronecker powerRadix16 1765
    powerBound15 powerBound1
  · norm_num [powerRadix16]
  · exact powerDigits15_length
  · exact powerDigits16_length
  · exact fun x hx => (powerDigits15_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound15, powerBound1, powerRadix16]
  · intro z hz; exact (powerDigits16_lt z hz).trans (by
      norm_num [powerBound16, powerRadix16])
  · exact powerDigits16_kronecker

end Submission.Helpers
