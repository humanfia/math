import Submission.QPowerData41_16

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound17 : Nat := 10 ^ 939

lemma powerDigits17_length : powerDigits17.length = 1765 := by decide
lemma powerDigits17_lt (x : Nat) (hx : x ∈ powerDigits17) :
    x < powerBound17 := by
  have hall : powerDigits17.all
      (fun y => decide (y < powerBound17)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix17 : Nat := 10 ^ 1142

set_option maxHeartbeats 0 in
theorem powerDigits17_kronecker :
    (Nat.ofDigits powerRadix17 powerDigits16 *
        Nat.ofDigits powerRadix17 powerDigits1) %
      powerRadix17 ^ 1765 =
        Nat.ofDigits powerRadix17 powerDigits17 := by
  decide

theorem powerDigits17_mul :
    padDigits 1765 (digitMul powerDigits16 powerDigits1) =
      powerDigits17 := by
  apply digitMul_eq_of_kronecker powerRadix17 1765
    powerBound16 powerBound1
  · norm_num [powerRadix17]
  · exact powerDigits16_length
  · exact powerDigits17_length
  · exact fun x hx => (powerDigits16_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound16, powerBound1, powerRadix17]
  · intro z hz; exact (powerDigits17_lt z hz).trans (by
      norm_num [powerBound17, powerRadix17])
  · exact powerDigits17_kronecker

end Submission.Helpers
