import Submission.QPowerData41_08

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound9 : Nat := 10 ^ 684

lemma powerDigits9_length : powerDigits9.length = 1765 := by decide
lemma powerDigits9_lt (x : Nat) (hx : x ∈ powerDigits9) :
    x < powerBound9 := by
  have hall : powerDigits9.all
      (fun y => decide (y < powerBound9)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix9 : Nat := 10 ^ 876

set_option maxHeartbeats 0 in
theorem powerDigits9_kronecker :
    (Nat.ofDigits powerRadix9 powerDigits8 *
        Nat.ofDigits powerRadix9 powerDigits1) %
      powerRadix9 ^ 1765 =
        Nat.ofDigits powerRadix9 powerDigits9 := by
  decide

theorem powerDigits9_mul :
    padDigits 1765 (digitMul powerDigits8 powerDigits1) =
      powerDigits9 := by
  apply digitMul_eq_of_kronecker powerRadix9 1765
    powerBound8 powerBound1
  · norm_num [powerRadix9]
  · exact powerDigits8_length
  · exact powerDigits9_length
  · exact fun x hx => (powerDigits8_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound8, powerBound1, powerRadix9]
  · intro z hz; exact (powerDigits9_lt z hz).trans (by
      norm_num [powerBound9, powerRadix9])
  · exact powerDigits9_kronecker

end Submission.Helpers
