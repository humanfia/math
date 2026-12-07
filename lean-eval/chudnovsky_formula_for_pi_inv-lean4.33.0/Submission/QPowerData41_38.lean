import Submission.QPowerData41_37

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound38 : Nat := 10 ^ 1396

lemma powerDigits38_length : powerDigits38.length = 1765 := by decide
lemma powerDigits38_lt (x : Nat) (hx : x ∈ powerDigits38) :
    x < powerBound38 := by
  have hall : powerDigits38.all
      (fun y => decide (y < powerBound38)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix38 : Nat := 10 ^ 1609

set_option maxHeartbeats 0 in
theorem powerDigits38_kronecker :
    (Nat.ofDigits powerRadix38 powerDigits37 *
        Nat.ofDigits powerRadix38 powerDigits1) %
      powerRadix38 ^ 1765 =
        Nat.ofDigits powerRadix38 powerDigits38 := by
  decide

theorem powerDigits38_mul :
    padDigits 1765 (digitMul powerDigits37 powerDigits1) =
      powerDigits38 := by
  apply digitMul_eq_of_kronecker powerRadix38 1765
    powerBound37 powerBound1
  · norm_num [powerRadix38]
  · exact powerDigits37_length
  · exact powerDigits38_length
  · exact fun x hx => (powerDigits37_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound37, powerBound1, powerRadix38]
  · intro z hz; exact (powerDigits38_lt z hz).trans (by
      norm_num [powerBound38, powerRadix38])
  · exact powerDigits38_kronecker

end Submission.Helpers
