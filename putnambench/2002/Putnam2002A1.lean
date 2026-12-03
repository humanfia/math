import Mathlib

open Nat

abbrev putnam_2002_a1_solution : ℕ → ℕ → ℝ := fun k n => (-(k : ℝ)) ^ n * (Nat.factorial n : ℝ)
/--
Let $k$ be a fixed positive integer. The $n$-th derivative of $\frac{1}{x^k-1}$ has the form $\frac{P_n(x)}{(x^k-1)^{n+1}}$ where $P_n(x)$ is a polynomial. Find $P_n(1)$.
-/
theorem putnam_2002_a1
(k : ℕ)
(P : ℕ → Polynomial ℝ)
(kpos : k > 0)
(Pderiv : ∀ n x, iteratedDeriv n (fun x' : ℝ => 1 / (x' ^ k - 1)) x = ((P n).eval x) / ((x ^ k - 1) ^ (n + 1)))
: ∀ n, (P n).eval 1 = putnam_2002_a1_solution k n := by
  have hP0_eval {x : ℝ} (hx : x ^ k - 1 ≠ 0) : (P 0).eval x = 1 := by
    have h := Pderiv 0 x
    simp only [iteratedDeriv_zero, zero_add, pow_one] at h
    exact (div_left_inj' hx).mp h.symm
  have hP0 : P 0 = 1 := by
    refine Polynomial.eq_of_infinite_eval_eq (P 0) 1 ?_
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 2 : ℕ) : ℝ)) ?_ ?_
    · intro a b hab
      have hnat : a + 2 = b + 2 := Nat.cast_injective (R := ℝ) hab
      omega
    · intro n
      have hx1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
        norm_num [Nat.cast_add]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hxne : ((n + 2 : ℕ) : ℝ) ^ k - 1 ≠ 0 := by
        have hpow : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ k := one_lt_pow₀ hx1 (Nat.ne_of_gt kpos)
        exact sub_ne_zero.mpr (ne_of_gt hpow)
      simpa using hP0_eval hxne
  have hrec_eval (n : ℕ) {x : ℝ} (hx : x ^ k - 1 ≠ 0) :
      (P (n + 1)).eval x =
        ((P n).derivative).eval x * (x ^ k - 1) -
          (((n + 1 : ℕ) : ℝ) * (k : ℝ)) * (P n).eval x * x ^ (k - 1) := by
    have hderiv :
        deriv (fun y : ℝ => ((P n).eval y) / ((y ^ k - 1) ^ (n + 1))) x =
          ((((P n).derivative).eval x) * (x ^ k - 1) -
            (((n + 1 : ℕ) : ℝ) * (k : ℝ)) * ((P n).eval x) * x ^ (k - 1)) /
            ((x ^ k - 1) ^ (n + 2)) := by
      have hraw :
          deriv (fun y : ℝ => ((P n).eval y) / ((y ^ k - 1) ^ (n + 1))) x =
            ((((P n).derivative).eval x) * ((x ^ k - 1) ^ (n + 1)) -
              ((P n).eval x) * (((n + 1 : ℕ) : ℝ) * (x ^ k - 1) ^ n * ((k : ℝ) * x ^ (k - 1)))) /
              (((x ^ k - 1) ^ (n + 1)) ^ 2) := by
        have hp : DifferentiableAt ℝ (fun y : ℝ => (P n).eval y) x := ((P n).hasDerivAt x).differentiableAt
        have hg : DifferentiableAt ℝ (fun y : ℝ => y ^ k - 1) x := by
          exact ((differentiableAt_fun_id : DifferentiableAt ℝ (fun y : ℝ => y) x).pow k).sub_const 1
        have hden : DifferentiableAt ℝ (fun y : ℝ => (y ^ k - 1) ^ (n + 1)) x := hg.pow (n + 1)
        have hdiv := deriv_div hp hden (pow_ne_zero (n + 1) hx)
        rw [((P n).hasDerivAt x).deriv] at hdiv
        have hgderiv : deriv (fun y : ℝ => y ^ k - 1) x = (k : ℝ) * x ^ (k - 1) := by
          have hsub := deriv_sub ((differentiableAt_fun_id : DifferentiableAt ℝ (fun y : ℝ => y) x).pow k) (differentiableAt_const (1 : ℝ))
          rw [deriv_pow (differentiableAt_fun_id : DifferentiableAt ℝ (fun y : ℝ => y) x) k] at hsub
          simp [deriv_const] at hsub ⊢
        have hdenderiv : deriv (fun y : ℝ => (y ^ k - 1) ^ (n + 1)) x =
            ((n + 1 : ℕ) : ℝ) * (x ^ k - 1) ^ n * ((k : ℝ) * x ^ (k - 1)) := by
          have hpow := deriv_pow hg (n + 1)
          rw [hgderiv] at hpow
          simp [Nat.cast_add, mul_assoc] at hpow ⊢
        rw [hdenderiv] at hdiv
        simpa [Pi.div_apply, Nat.cast_add, add_comm, add_left_comm, add_assoc, mul_assoc] using hdiv
      rw [hraw]
      field_simp [hx]
      ring
    have hiter : iteratedDeriv (n + 1) (fun x' : ℝ => 1 / (x' ^ k - 1)) x =
        deriv (fun y : ℝ => ((P n).eval y) / ((y ^ k - 1) ^ (n + 1))) x := by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv n (fun x' : ℝ => 1 / (x' ^ k - 1)) =
          fun y : ℝ => ((P n).eval y) / ((y ^ k - 1) ^ (n + 1)) := by
        funext y
        exact Pderiv n y
      rw [hfun]
    have hquot : ((P (n + 1)).eval x) / ((x ^ k - 1) ^ (n + 2)) =
        ((((P n).derivative).eval x) * (x ^ k - 1) -
          (((n + 1 : ℕ) : ℝ) * (k : ℝ)) * ((P n).eval x) * x ^ (k - 1)) /
          ((x ^ k - 1) ^ (n + 2)) := by
      exact (Pderiv (n + 1) x).symm.trans (hiter.trans hderiv)
    exact (div_left_inj' (pow_ne_zero (n + 2) hx)).mp hquot
  have hrec_poly (n : ℕ) :
      P (n + 1) =
        (P n).derivative * (Polynomial.X ^ k - 1) -
          Polynomial.C ((((n + 1 : ℕ) : ℝ) * (k : ℝ))) * P n * Polynomial.X ^ (k - 1) := by
    refine Polynomial.eq_of_infinite_eval_eq (P (n + 1))
      ((P n).derivative * (Polynomial.X ^ k - 1) -
        Polynomial.C ((((n + 1 : ℕ) : ℝ) * (k : ℝ))) * P n * Polynomial.X ^ (k - 1)) ?_
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + 2 : ℕ) : ℝ)) ?_ ?_
    · intro a b hab
      have hnat : a + 2 = b + 2 := Nat.cast_injective (R := ℝ) hab
      omega
    · intro m
      have hx1 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        norm_num [Nat.cast_add]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hxne : ((m + 2 : ℕ) : ℝ) ^ k - 1 ≠ 0 := by
        have hpow : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ k := one_lt_pow₀ hx1 (Nat.ne_of_gt kpos)
        exact sub_ne_zero.mpr (ne_of_gt hpow)
      simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, mul_assoc] using hrec_eval n hxne
  have hrec_one (n : ℕ) :
      (P (n + 1)).eval 1 = -((((n + 1 : ℕ) : ℝ) * (k : ℝ)) * (P n).eval 1) := by
    have h := congrArg (fun q : Polynomial ℝ => q.eval 1) (hrec_poly n)
    simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, one_pow, mul_assoc] using h
  intro n
  induction n with
  | zero =>
      simp [putnam_2002_a1_solution, hP0]
  | succ n ih =>
      rw [hrec_one n, ih]
      change -(((n + 1 : ℕ) : ℝ) * (k : ℝ) * ((-(k : ℝ)) ^ n * (Nat.factorial n : ℝ))) =
        (-(k : ℝ)) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)
      rw [Nat.factorial_succ]
      norm_num [Nat.cast_mul, Nat.cast_add, pow_succ]
      ring
