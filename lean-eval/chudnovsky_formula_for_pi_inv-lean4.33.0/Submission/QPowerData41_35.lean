import Submission.QPowerData41_34

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound35 : Nat := 10 ^ 1341

lemma powerDigits35_length : powerDigits35.length = 1765 := by decide
lemma powerDigits35_lt (x : Nat) (hx : x ∈ powerDigits35) :
    x < powerBound35 := by
  have hall : powerDigits35.all
      (fun y => decide (y < powerBound35)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix35 : Nat := 10 ^ 1553

set_option maxHeartbeats 0 in
theorem powerDigits35_kronecker :
    (Nat.ofDigits powerRadix35 powerDigits34 *
        Nat.ofDigits powerRadix35 powerDigits1) %
      powerRadix35 ^ 1765 =
        Nat.ofDigits powerRadix35 powerDigits35 := by
  decide

theorem powerDigits35_mul :
    padDigits 1765 (digitMul powerDigits34 powerDigits1) =
      powerDigits35 := by
  apply digitMul_eq_of_kronecker powerRadix35 1765
    powerBound34 powerBound1
  · norm_num [powerRadix35]
  · exact powerDigits34_length
  · exact powerDigits35_length
  · exact fun x hx => (powerDigits34_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound34, powerBound1, powerRadix35]
  · intro z hz; exact (powerDigits35_lt z hz).trans (by
      norm_num [powerBound35, powerRadix35])
  · exact powerDigits35_kronecker

end Submission.Helpers
