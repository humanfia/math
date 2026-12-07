import Mathlib

open Set Filter Topology Real Polynomial Function

abbrev putnam_1985_b2_solution : ℕ → ℕ := fun n => if n = 101 then 99 else 0

private noncomputable def putnam_1985_b2_poly : ℕ → Polynomial ℕ
  | 0 => 1
  | n + 1 => X * (X + C (n + 1)) ^ n

private lemma putnam_1985_b2_poly_derivative (n : ℕ) :
    derivative (putnam_1985_b2_poly (n + 1)) =
      (n + 1) * (Polynomial.comp (putnam_1985_b2_poly n) (X + 1)) := by
  cases n with
  | zero =>
      simp [putnam_1985_b2_poly]
  | succ n =>
      simp [putnam_1985_b2_poly, derivative_mul, derivative_pow]
      ring_nf

private lemma polynomial_eq_of_derivative_eq_eval_zero {p q : Polynomial ℕ}
    (hderiv : derivative p = derivative q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  ext k
  cases k with
  | zero =>
      simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  | succ k =>
      have hcoeff := congrArg (fun r : Polynomial ℕ => r.coeff k) hderiv
      change (derivative p).coeff k = (derivative q).coeff k at hcoeff
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hcoeff
      exact Nat.mul_right_cancel (Nat.succ_pos k) hcoeff

/--
Define polynomials $f_n(x)$ for $n \geq 0$ by $f_0(x)=1$, $f_n(0)=0$ for $n \geq 1$, and
\[
\frac{d}{dx} f_{n+1}(x) = (n+1)f_n(x+1)
\]
for $n \geq 0$. Find, with proof, the explicit factorization of $f_{100}(1)$ into powers of distinct primes.
-/
theorem putnam_1985_b2
  (f : ℕ -> Polynomial ℕ)
  (hf0x : f 0 = 1)
  (hfn0 : ∀ n ≥ 1, (f n).eval 0 = 0)
  (hfderiv : ∀ n : ℕ, derivative (f (n + 1)) = (n + 1) * (Polynomial.comp (f n) (X + 1)))
  : Nat.factorization ((f 100).eval 1) = putnam_1985_b2_solution :=
by
  have hf_poly : ∀ n : ℕ, f n = putnam_1985_b2_poly n := by
    intro n
    induction n with
    | zero =>
        simpa [putnam_1985_b2_poly] using hf0x
    | succ n ih =>
        apply polynomial_eq_of_derivative_eq_eval_zero
        · calc
            derivative (f (n + 1)) =
                (n + 1) * (Polynomial.comp (f n) (X + 1)) := hfderiv n
            _ = (n + 1) * (Polynomial.comp (putnam_1985_b2_poly n) (X + 1)) := by
                rw [ih]
            _ = derivative (putnam_1985_b2_poly (n + 1)) :=
                (putnam_1985_b2_poly_derivative n).symm
        · calc
            (f (n + 1)).eval 0 = 0 := hfn0 (n + 1) (Nat.succ_pos n)
            _ = (putnam_1985_b2_poly (n + 1)).eval 0 := by
                cases n <;> simp [putnam_1985_b2_poly]
  have hf100 : (f 100).eval 1 = 101 ^ 99 := by
    rw [hf_poly 100]
    norm_num [putnam_1985_b2_poly]
  rw [hf100]
  rw [Nat.Prime.factorization_pow]
  · ext n
    by_cases h : n = 101 <;> simp [putnam_1985_b2_solution, h]
  · norm_num
