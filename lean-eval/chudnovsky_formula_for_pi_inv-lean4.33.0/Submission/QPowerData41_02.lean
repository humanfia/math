import Submission.QPowerGenerated41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound2 : Nat := 10 ^ 322

lemma powerDigits2_length : powerDigits2.length = 1765 := by decide
lemma powerDigits2_lt (x : Nat) (hx : x ∈ powerDigits2) :
    x < powerBound2 := by
  have hall : powerDigits2.all
      (fun y => decide (y < powerBound2)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix2 : Nat := 10 ^ 458

set_option maxHeartbeats 0 in
theorem powerDigits2_kronecker :
    (Nat.ofDigits powerRadix2 powerDigits1 *
        Nat.ofDigits powerRadix2 powerDigits1) %
      powerRadix2 ^ 1765 =
        Nat.ofDigits powerRadix2 powerDigits2 := by
  decide

theorem powerDigits2_mul :
    padDigits 1765 (digitMul powerDigits1 powerDigits1) =
      powerDigits2 := by
  apply digitMul_eq_of_kronecker powerRadix2 1765
    powerBound1 powerBound1
  · norm_num [powerRadix2]
  · exact powerDigits1_length
  · exact powerDigits2_length
  · exact fun x hx => (powerDigits1_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound1, powerBound1, powerRadix2]
  · intro z hz; exact (powerDigits2_lt z hz).trans (by
      norm_num [powerBound2, powerRadix2])
  · exact powerDigits2_kronecker

end Submission.Helpers
