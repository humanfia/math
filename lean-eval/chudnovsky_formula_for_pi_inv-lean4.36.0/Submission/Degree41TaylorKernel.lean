import Submission.Degree41TaylorData

set_option warningAsError false

namespace Degree41TaylorKernel

open scoped BigOperators

noncomputable def oddPrefixPolynomialAux : Nat → Polynomial ℤ
  | 0 => 1
  | N + 1 => oddPrefixPolynomialAux N * (1 + Polynomial.X ^ (2 * N + 1))

noncomputable def oddPrefixPolynomial : Polynomial ℤ :=
  oddPrefixPolynomialAux 71

theorem oddPrefixPolynomialAux_coeff (N n : Nat)
    (hn : n < Degree41Finite.cutoff) :
    (oddPrefixPolynomialAux N).coeff n =
      Degree41Finite.coeff (oddPrefixTruncAux N) n := by
  induction N generalizing n with
  | zero =>
      by_cases h : n = 0
      · subst n
        simp [oddPrefixPolynomialAux, Polynomial.coeff_one, oddPrefixTruncAux,
          Degree41Finite.coeff, Array.getD]
      · rw [oddPrefixPolynomialAux, Polynomial.coeff_one, ite_eq_right h]
        simp [oddPrefixTruncAux, Degree41Finite.coeff, Array.getD, h]
  | succ N ih =>
      rw [oddPrefixPolynomialAux, oddPrefixTruncAux,
        coeff_multiplyOneAddMonomial _ _ _ hn]
      simp only [mul_add, mul_one, Polynomial.coeff_add,
        Polynomial.coeff_mul_X_pow']
      split_ifs with h
      · rw [ih n hn, ih (n - (2 * N + 1)) (lt_of_le_of_lt (Nat.sub_le _ _) hn)]
      · rw [ih n hn]

theorem oddPrefixPolynomial_coeff (n : Nat) (hn : n < Degree41Finite.cutoff) :
    oddPrefixPolynomial.coeff n = Degree41Finite.coeff oddPrefixTrunc n := by
  simpa only [oddPrefixPolynomial, oddPrefixTrunc] using
    oddPrefixPolynomialAux_coeff 71 n hn

end Degree41TaylorKernel
