import Submission.QPolynomial41PrincipalCoefficientBounds

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

lemma phi41PrincipalDigits_lt_base (positive : Bool) {z : Nat}
    (hz : z ∈ phi41PrincipalDigits positive) :
    z < phi41PrincipalCoefficientBound + 1 :=
  Nat.lt_succ_of_le (phi41PrincipalDigits_le positive hz)

lemma ofDigits_mod_take (base modulus k : Nat) (xs : List Nat)
    (hk : k ≤ xs.length) (hdiv : modulus ∣ base ^ k) :
    Nat.ofDigits base xs % modulus =
      Nat.ofDigits base (xs.take k) % modulus := by
  nth_rewrite 1 [← List.take_append_drop k xs]
  rw [Nat.ofDigits_append, List.length_take, min_eq_left hk]
  rw [Nat.add_mod, Nat.mul_mod,
    Nat.mod_eq_zero_of_dvd hdiv, zero_mul]
  simp

end Submission.Helpers
