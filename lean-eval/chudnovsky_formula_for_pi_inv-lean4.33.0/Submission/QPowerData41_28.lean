import Submission.QPowerData41_27

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound28 : Nat := 10 ^ 1202

lemma powerDigits28_length : powerDigits28.length = 1765 := by decide
lemma powerDigits28_lt (x : Nat) (hx : x ∈ powerDigits28) :
    x < powerBound28 := by
  have hall : powerDigits28.all
      (fun y => decide (y < powerBound28)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix28 : Nat := 10 ^ 1411

set_option maxHeartbeats 0 in
theorem powerDigits28_kronecker :
    (Nat.ofDigits powerRadix28 powerDigits27 *
        Nat.ofDigits powerRadix28 powerDigits1) %
      powerRadix28 ^ 1765 =
        Nat.ofDigits powerRadix28 powerDigits28 := by
  decide

theorem powerDigits28_mul :
    padDigits 1765 (digitMul powerDigits27 powerDigits1) =
      powerDigits28 := by
  apply digitMul_eq_of_kronecker powerRadix28 1765
    powerBound27 powerBound1
  · norm_num [powerRadix28]
  · exact powerDigits27_length
  · exact powerDigits28_length
  · exact fun x hx => (powerDigits27_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound27, powerBound1, powerRadix28]
  · intro z hz; exact (powerDigits28_lt z hz).trans (by
      norm_num [powerBound28, powerRadix28])
  · exact powerDigits28_kronecker

end Submission.Helpers
