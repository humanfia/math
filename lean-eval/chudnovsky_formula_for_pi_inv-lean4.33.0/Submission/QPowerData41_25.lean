import Submission.QPowerData41_24

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def powerBound25 : Nat := 10 ^ 1136

lemma powerDigits25_length : powerDigits25.length = 1765 := by decide
lemma powerDigits25_lt (x : Nat) (hx : x ∈ powerDigits25) :
    x < powerBound25 := by
  have hall : powerDigits25.all
      (fun y => decide (y < powerBound25)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hall) x hx)

def powerRadix25 : Nat := 10 ^ 1345

set_option maxHeartbeats 0 in
theorem powerDigits25_kronecker :
    (Nat.ofDigits powerRadix25 powerDigits24 *
        Nat.ofDigits powerRadix25 powerDigits1) %
      powerRadix25 ^ 1765 =
        Nat.ofDigits powerRadix25 powerDigits25 := by
  decide

theorem powerDigits25_mul :
    padDigits 1765 (digitMul powerDigits24 powerDigits1) =
      powerDigits25 := by
  apply digitMul_eq_of_kronecker powerRadix25 1765
    powerBound24 powerBound1
  · norm_num [powerRadix25]
  · exact powerDigits24_length
  · exact powerDigits25_length
  · exact fun x hx => (powerDigits24_lt x hx).le
  · exact fun x hx => (powerDigits1_lt x hx).le
  · norm_num [powerBound24, powerBound1, powerRadix25]
  · intro z hz; exact (powerDigits25_lt z hz).trans (by
      norm_num [powerBound25, powerRadix25])
  · exact powerDigits25_kronecker

end Submission.Helpers
