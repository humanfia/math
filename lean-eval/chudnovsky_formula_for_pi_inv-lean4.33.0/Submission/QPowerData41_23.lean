import Submission.QPowerData41_22

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound23 : Nat := 10 ^ 1090

lemma powerDigits23_length : powerDigits23.length = 1765 := by decide
lemma powerDigits23_lt (x : Nat) (hx : x ∈ powerDigits23) :
    x < powerBound23 := by
  have hall : powerDigits23.all
      (fun y => decide (y < powerBound23)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix23 : Nat := 10 ^ 1298

set_option maxHeartbeats 0 in
theorem powerDigits23_kronecker :
    (Nat.ofDigits powerRadix23 powerDigits22 *
        Nat.ofDigits powerRadix23 powerDigits1) %
      powerRadix23 ^ 1765 =
        Nat.ofDigits powerRadix23 powerDigits23 := by
  decide

theorem powerDigits23_mul :
    padDigits 1765 (digitMul powerDigits22 powerDigits1) =
      powerDigits23 := by
  apply digitMul_eq_of_kronecker powerRadix23 1765
    powerBound22 powerBound1
  · norm_num [powerRadix23]
  · exact powerDigits22_length
  · exact powerDigits23_length
  · exact fun x hx => (powerDigits22_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound22, powerBound1, powerRadix23]
  · intro z hz; exact (powerDigits23_lt z hz).trans (by
      norm_num [powerBound23, powerRadix23])
  · exact powerDigits23_kronecker

end Submission.Helpers
