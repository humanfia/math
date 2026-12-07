import Submission.QPowerData41_32

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound33 : Nat := 10 ^ 1303

lemma powerDigits33_length : powerDigits33.length = 1765 := by decide
lemma powerDigits33_lt (x : Nat) (hx : x ∈ powerDigits33) :
    x < powerBound33 := by
  have hall : powerDigits33.all
      (fun y => decide (y < powerBound33)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix33 : Nat := 10 ^ 1514

set_option maxHeartbeats 0 in
theorem powerDigits33_kronecker :
    (Nat.ofDigits powerRadix33 powerDigits32 *
        Nat.ofDigits powerRadix33 powerDigits1) %
      powerRadix33 ^ 1765 =
        Nat.ofDigits powerRadix33 powerDigits33 := by
  decide

theorem powerDigits33_mul :
    padDigits 1765 (digitMul powerDigits32 powerDigits1) =
      powerDigits33 := by
  apply digitMul_eq_of_kronecker powerRadix33 1765
    powerBound32 powerBound1
  · norm_num [powerRadix33]
  · exact powerDigits32_length
  · exact powerDigits33_length
  · exact fun x hx => (powerDigits32_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound32, powerBound1, powerRadix33]
  · intro z hz; exact (powerDigits33_lt z hz).trans (by
      norm_num [powerBound33, powerRadix33])
  · exact powerDigits33_kronecker

end Submission.Helpers
