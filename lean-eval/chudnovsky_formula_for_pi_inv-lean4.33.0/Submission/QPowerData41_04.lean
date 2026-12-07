import Submission.QPowerData41_03

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound4 : Nat := 10 ^ 456

lemma powerDigits4_length : powerDigits4.length = 1765 := by decide
lemma powerDigits4_lt (x : Nat) (hx : x ∈ powerDigits4) :
    x < powerBound4 := by
  have hall : powerDigits4.all
      (fun y => decide (y < powerBound4)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix4 : Nat := 10 ^ 626

set_option maxHeartbeats 0 in
theorem powerDigits4_kronecker :
    (Nat.ofDigits powerRadix4 powerDigits3 *
        Nat.ofDigits powerRadix4 powerDigits1) %
      powerRadix4 ^ 1765 =
        Nat.ofDigits powerRadix4 powerDigits4 := by
  decide

theorem powerDigits4_mul :
    padDigits 1765 (digitMul powerDigits3 powerDigits1) =
      powerDigits4 := by
  apply digitMul_eq_of_kronecker powerRadix4 1765
    powerBound3 powerBound1
  · norm_num [powerRadix4]
  · exact powerDigits3_length
  · exact powerDigits4_length
  · exact fun x hx => (powerDigits3_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound3, powerBound1, powerRadix4]
  · intro z hz; exact (powerDigits4_lt z hz).trans (by
      norm_num [powerBound4, powerRadix4])
  · exact powerDigits4_kronecker

end Submission.Helpers
