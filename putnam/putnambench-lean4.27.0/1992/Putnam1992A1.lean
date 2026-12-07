import Mathlib

open Topology Filter

/--
Prove that $f(n) = 1-n$ is the only integer-valued function defined on the integers that satisfies the following conditions.
\begin{itemize}
\item[(i)] $f(f(n)) = n$, for all integers $n$;
\item[(ii)] $f(f(n+2)+2) = n$ for all integers $n$;
\item[(iii)] $f(0) = 1$.
\end{itemize}
-/
theorem putnam_1992_a1
  (f : ℤ → ℤ) :
  (f = fun n ↦ 1 - n) ↔
  (∀ n : ℤ, f (f n) = n) ∧ (∀ n : ℤ, f (f (n + 2) + 2) = n) ∧ (f 0 = 1) :=
by
  constructor
  · intro hf
    subst f
    constructor
    · intro n
      ring
    · constructor
      · intro n
        ring
      · norm_num
  · rintro ⟨hff, hshift, h0⟩
    have h1 : f 1 = 0 := by
      have h := hff 0
      simpa [h0] using h
    have hstep : ∀ n : ℤ, f (n + 2) = f n - 2 := by
      intro n
      have h := congrArg f (hshift n)
      rw [hff (f (n + 2) + 2)] at h
      linarith
    have hstep_sub : ∀ n : ℤ, f (n - 2) = f n + 2 := by
      intro n
      have h := hstep (n - 2)
      rw [show n - 2 + 2 = n by ring] at h
      linarith
    have h_even : ∀ k : ℤ, f (2 * k) = 1 - 2 * k := by
      intro k
      induction k using Int.induction_on with
      | zero =>
          simpa using h0
      | succ i ih =>
          rw [show 2 * ((i : ℤ) + 1) = 2 * (i : ℤ) + 2 by ring]
          rw [hstep (2 * (i : ℤ)), ih]
          ring
      | pred i ih =>
          rw [show 2 * (-(i : ℤ) - 1) = 2 * (-(i : ℤ)) - 2 by ring]
          rw [hstep_sub (2 * (-(i : ℤ))), ih]
          ring
    have h_odd : ∀ k : ℤ, f (2 * k + 1) = 1 - (2 * k + 1) := by
      intro k
      induction k using Int.induction_on with
      | zero =>
          simpa using h1
      | succ i ih =>
          rw [show 2 * ((i : ℤ) + 1) + 1 = (2 * (i : ℤ) + 1) + 2 by ring]
          rw [hstep (2 * (i : ℤ) + 1), ih]
          ring
      | pred i ih =>
          rw [show 2 * (-(i : ℤ) - 1) + 1 = (2 * (-(i : ℤ)) + 1) - 2 by ring]
          rw [hstep_sub (2 * (-(i : ℤ)) + 1), ih]
          ring
    funext n
    rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
    · rw [hk]
      exact h_even k
    · rw [hk]
      exact h_odd k
