import Mathlib

open Polynomial
open Polynomial.Chebyshev

private lemma putnam_2017_a2_chebyshev_S_sq_sub_one_eq_mul
    (R : Type*) [CommRing R] (n : ℤ) :
    S R (n + 1) ^ 2 - 1 = S R n * S R (n + 2) := by
  have hsq := S_sq_add_S_sq R n
  have hrec := S_add_two R n
  calc
    S R (n + 1) ^ 2 - 1 = X * S R n * S R (n + 1) - S R n ^ 2 := by
      rw [← hsq]
      ring
    _ = S R n * S R (n + 2) := by
      rw [hrec]
      ring

private lemma putnam_2017_a2_chebyshev_S_natCast_ne_zero (n : ℕ) :
    S ℚ (n : ℤ) ≠ 0 := by
  intro h
  have hzero : ((n : ℤ) + 1 : ℚ) = 0 := by
    simpa using congr_arg (Polynomial.eval (2 : ℚ)) h
  have hne : ((n : ℤ) + 1) ≠ 0 := by omega
  exact hne (by exact_mod_cast hzero)

/--
Let $Q_0(x)=1$, $Q_1(x)=x$, and $Q_n(x)=\frac{(Q_{n-1}(x))^2-1}{Q_{n-2}(x)}$ for all $n \geq 2$. Show that, whenever $n$ is a positive integer, $Q_n(x)$ is equal to a polynomial with integer coefficients.
-/
theorem putnam_2017_a2
    (Q : ℕ → RatFunc ℚ)
    (hQbase : Q 0 = 1 ∧ Q 1 = (X : ℚ[X]))
    (hQn : ∀ n, Q (n + 2) = (Q (n + 1) ^ 2 - 1) / Q n)
    (n : ℕ) (hn : 0 < n) :
    ∃ P : ℤ[X], Q n = P.map (Int.castRingHom ℚ) := by
  have _ : 0 < n := hn
  have hQcheb : ∀ m : ℕ,
      Q m = algebraMap ℚ[X] (RatFunc ℚ) (S ℚ (m : ℤ)) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
        simpa using hQbase.1
    | one =>
        simpa using hQbase.2
    | more k ihk ihk1 =>
        have hmul :
            algebraMap ℚ[X] (RatFunc ℚ) (S ℚ ((k + 1 : ℕ) : ℤ)) ^ 2 - 1 =
              algebraMap ℚ[X] (RatFunc ℚ) (S ℚ (k : ℤ)) *
                algebraMap ℚ[X] (RatFunc ℚ) (S ℚ ((k + 2 : ℕ) : ℤ)) := by
          simpa using congr_arg (algebraMap ℚ[X] (RatFunc ℚ))
            (putnam_2017_a2_chebyshev_S_sq_sub_one_eq_mul ℚ (k : ℤ))
        have hden :
            algebraMap ℚ[X] (RatFunc ℚ) (S ℚ (k : ℤ)) ≠ 0 :=
          RatFunc.algebraMap_ne_zero (putnam_2017_a2_chebyshev_S_natCast_ne_zero k)
        calc
          Q (k + 2) = (Q (k + 1) ^ 2 - 1) / Q k := hQn k
          _ =
              (algebraMap ℚ[X] (RatFunc ℚ) (S ℚ ((k + 1 : ℕ) : ℤ)) ^ 2 - 1) /
                algebraMap ℚ[X] (RatFunc ℚ) (S ℚ (k : ℤ)) := by
            rw [ihk, ihk1]
          _ =
              (algebraMap ℚ[X] (RatFunc ℚ) (S ℚ (k : ℤ)) *
                  algebraMap ℚ[X] (RatFunc ℚ) (S ℚ ((k + 2 : ℕ) : ℤ))) /
                algebraMap ℚ[X] (RatFunc ℚ) (S ℚ (k : ℤ)) := by
            rw [hmul]
          _ = algebraMap ℚ[X] (RatFunc ℚ) (S ℚ ((k + 2 : ℕ) : ℤ)) := by
            exact mul_div_cancel_left₀ _ hden
  refine ⟨S ℤ (n : ℤ), ?_⟩
  simpa using hQcheb n
