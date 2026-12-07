import Mathlib

/--
Let $(x_n)_{n \geq 0}$ be a sequence of nonzero real numbers such that $x_n^2-x_{n-1}x_{n+1}=1$ for $n=1,2,3,\dots$. Prove there exists a real number $a$ such that $x_{n+1}=ax_n-x_{n-1}$ for all $n \geq 1$.
-/
theorem putnam_1993_a2
(x : ℕ → ℝ)
(xnonzero : ∀ n : ℕ, x n ≠ 0)
(hx : ∀ n ≥ 1, (x n) ^ 2 - x (n - 1) * x (n + 1) = 1)
: ∃ a : ℝ, ∀ n ≥ 1, x (n + 1) = a * x n - x (n - 1) :=
by
  let a : ℝ := (x 2 + x 0) / x 1
  use a
  have hstep :
      ∀ n ≥ 1,
        (x (n + 2) + x n) / x (n + 1) =
          (x (n + 1) + x (n - 1)) / x n := by
    intro n hn
    have hnz : x n ≠ 0 := xnonzero n
    have hnz1 : x (n + 1) ≠ 0 := xnonzero (n + 1)
    have h0 := hx n hn
    have h1raw := hx (n + 1) (by omega)
    have h1 : (x (n + 1)) ^ 2 - x n * x (n + 2) = 1 := by
      simpa [
        show n + 1 - 1 = n by omega,
        show n + 1 + 1 = n + 2 by omega] using h1raw
    field_simp [hnz, hnz1]
    ring_nf at h0 h1 ⊢
    nlinarith
  have hconst :
      ∀ n ≥ 1, (x (n + 1) + x (n - 1)) / x n = a := by
    intro n hn
    refine Nat.le_induction ?base ?step n hn
    · simp [a]
    · intro k hk ih
      calc
        (x ((k + 1) + 1) + x ((k + 1) - 1)) / x (k + 1)
            = (x (k + 1) + x (k - 1)) / x k := by
              simpa [Nat.add_assoc] using hstep k hk
        _ = a := ih
  intro n hn
  have hnz : x n ≠ 0 := xnonzero n
  have hs := hconst n hn
  field_simp [hnz] at hs
  linarith
