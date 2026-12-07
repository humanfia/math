import Mathlib

open Polynomial

abbrev putnam_2016_a1_solution : ℕ := 8
-- 8
/--
Find the smallest positive integer $j$ such that for every polynomial $p(x)$ with integer coefficients and for every integer $k$, the integer \[ p^{(j)}(k) = \left. \frac{d^j}{dx^j} p(x) \right|_{x=k} \] (the $j$-th derivative of $p(x)$ at $k$) is divisible by 2016.
-/
theorem putnam_2016_a1 :
  IsLeast {j : ℕ | 0 < j ∧ ∀ P : ℤ[X], ∀ k : ℤ, 2016 ∣ (derivative^[j] P).eval k} putnam_2016_a1_solution :=
by
  rw [putnam_2016_a1_solution]
  constructor
  · constructor
    · norm_num
    · intro P k
      have hfac : (2016 : ℤ) ∣ (Nat.factorial 8 : ℤ) := by norm_num [Nat.factorial]
      exact dvd_trans hfac (by
        rw [Polynomial.iterate_derivative_eq_factorial_smul_sum P 8]
        refine
          ⟨(∑ x ∈ ((derivative^[8] P).support),
              Polynomial.C ((x + 8).choose 8 • P.coeff (x + 8)) * Polynomial.X ^ x).eval k,
            ?_⟩
        simp [nsmul_eq_mul])
  · intro j hj
    have hdvd_eval := hj.2 (Polynomial.X ^ j : ℤ[X]) 0
    have hdvd_fact : (2016 : ℤ) ∣ (Nat.factorial j : ℤ) := by
      simpa [Polynomial.iterate_derivative_X_pow_eq_natCast_mul, Nat.descFactorial_self] using
        hdvd_eval
    by_contra hnot
    have hjle : j ≤ 7 := by omega
    have hdvd_nat : (Nat.factorial j : ℤ) ∣ (Nat.factorial 7 : ℤ) := by
      exact_mod_cast Nat.factorial_dvd_factorial hjle
    have h2016 : (2016 : ℤ) ∣ (Nat.factorial 7 : ℤ) := dvd_trans hdvd_fact hdvd_nat
    norm_num [Nat.factorial] at h2016
