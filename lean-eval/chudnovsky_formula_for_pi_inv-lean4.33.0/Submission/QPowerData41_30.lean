import Submission.QPowerData41_29

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound30 : Nat := 10 ^ 1243

lemma powerDigits30_length : powerDigits30.length = 1765 := by decide
lemma powerDigits30_lt (x : Nat) (hx : x ∈ powerDigits30) :
    x < powerBound30 := by
  have hall : powerDigits30.all
      (fun y => decide (y < powerBound30)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix30 : Nat := 10 ^ 1453

set_option maxHeartbeats 0 in
theorem powerDigits30_kronecker :
    (Nat.ofDigits powerRadix30 powerDigits29 *
        Nat.ofDigits powerRadix30 powerDigits1) %
      powerRadix30 ^ 1765 =
        Nat.ofDigits powerRadix30 powerDigits30 := by
  decide

theorem powerDigits30_mul :
    padDigits 1765 (digitMul powerDigits29 powerDigits1) =
      powerDigits30 := by
  apply digitMul_eq_of_kronecker powerRadix30 1765
    powerBound29 powerBound1
  · norm_num [powerRadix30]
  · exact powerDigits29_length
  · exact powerDigits30_length
  · exact fun x hx => (powerDigits29_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound29, powerBound1, powerRadix30]
  · intro z hz; exact (powerDigits30_lt z hz).trans (by
      norm_num [powerBound30, powerRadix30])
  · exact powerDigits30_kronecker

end Submission.Helpers
