import Mathlib

private def putnam_2015_a2_step (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, 4 * p.2 - p.1)

private def putnam_2015_a2_pair : ℕ → ℤ × ℤ
  | 0 => (1, 2)
  | n + 1 => putnam_2015_a2_step (putnam_2015_a2_pair n)

-- Note: this problem has several possible correct solutions; this is the one shown on the solutions document
abbrev putnam_2015_a2_solution : ℕ := 181
-- 181
/--
Let $a_0=1$, $a_1=2$, and $a_n=4a_{n-1}-a_{n-2}$ for $n \geq 2$. Find an odd prime factor of $a_{2015}$.
-/
theorem putnam_2015_a2
(a : ℕ → ℤ)
(abase : a 0 = 1 ∧ a 1 = 2)
(arec : ∀ n ≥ 2, a n = 4 * a (n - 1) - a (n - 2))
: Odd putnam_2015_a2_solution ∧ putnam_2015_a2_solution.Prime ∧ ((putnam_2015_a2_solution : ℤ) ∣ a 2015) :=
by
  have hpair : ∀ n, a n = (putnam_2015_a2_pair n).1 ∧
      a (n + 1) = (putnam_2015_a2_pair n).2 := by
    intro n
    induction n with
    | zero =>
        constructor
        · simpa using abase.1
        · simpa using abase.2
    | succ n ih =>
        constructor
        · simpa [putnam_2015_a2_pair, putnam_2015_a2_step] using ih.2
        · change a (n + 2) = (putnam_2015_a2_pair (n + 1)).2
          have hrec := arec (n + 2) (by omega)
          have hsub_one : n + 2 - 1 = n + 1 := by omega
          have hsub_two : n + 2 - 2 = n := by omega
          rw [hrec, hsub_one, hsub_two, ih.2, ih.1]
          rfl
  refine ⟨by norm_num [putnam_2015_a2_solution], by norm_num [putnam_2015_a2_solution], ?_⟩
  rw [(hpair 2015).1]
  native_decide
