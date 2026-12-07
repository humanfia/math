import Submission.QPowerData41_33

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound34 : Nat := 10 ^ 1322

lemma powerDigits34_length : powerDigits34.length = 1765 := by decide
lemma powerDigits34_lt (x : Nat) (hx : x ∈ powerDigits34) :
    x < powerBound34 := by
  have hall : powerDigits34.all
      (fun y => decide (y < powerBound34)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix34 : Nat := 10 ^ 1534

set_option maxHeartbeats 0 in
theorem powerDigits34_kronecker :
    (Nat.ofDigits powerRadix34 powerDigits33 *
        Nat.ofDigits powerRadix34 powerDigits1) %
      powerRadix34 ^ 1765 =
        Nat.ofDigits powerRadix34 powerDigits34 := by
  decide

theorem powerDigits34_mul :
    padDigits 1765 (digitMul powerDigits33 powerDigits1) =
      powerDigits34 := by
  apply digitMul_eq_of_kronecker powerRadix34 1765
    powerBound33 powerBound1
  · norm_num [powerRadix34]
  · exact powerDigits33_length
  · exact powerDigits34_length
  · exact fun x hx => (powerDigits33_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound33, powerBound1, powerRadix34]
  · intro z hz; exact (powerDigits34_lt z hz).trans (by
      norm_num [powerBound34, powerRadix34])
  · exact powerDigits34_kronecker

end Submission.Helpers
