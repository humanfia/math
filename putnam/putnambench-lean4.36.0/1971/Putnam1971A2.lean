import Mathlib

open Set

private def putnam_1971_a2_orbit : ℕ → ℝ
  | 0 => 0
  | n + 1 => putnam_1971_a2_orbit n ^ 2 + 1

private lemma putnam_1971_a2_lt_sq_add_one (x : ℝ) : x < x ^ 2 + 1 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

private lemma putnam_1971_a2_orbit_strictMono :
    StrictMono putnam_1971_a2_orbit := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  rw [putnam_1971_a2_orbit]
  exact putnam_1971_a2_lt_sq_add_one _

private lemma putnam_1971_a2_eval_orbit
    {P : Polynomial ℝ}
    (h0 : P.eval 0 = 0)
    (hfe : ∀ x : ℝ, P.eval (x ^ 2 + 1) = (P.eval x) ^ 2 + 1) :
    ∀ n : ℕ, P.eval (putnam_1971_a2_orbit n) = putnam_1971_a2_orbit n := by
  intro n
  induction n with
  | zero =>
      simpa [putnam_1971_a2_orbit] using h0
  | succ n ih =>
      rw [putnam_1971_a2_orbit]
      calc
        P.eval (putnam_1971_a2_orbit n ^ 2 + 1)
            = (P.eval (putnam_1971_a2_orbit n)) ^ 2 + 1 := hfe _
        _ = putnam_1971_a2_orbit n ^ 2 + 1 := by rw [ih]

noncomputable abbrev putnam_1971_a2_solution : Set (Polynomial ℝ) := {Polynomial.X}
-- {Polynomial.X}
/--
Determine all polynomials $P(x)$ such that $P(x^2 + 1) = (P(x))^2 + 1$ and $P(0) = 0$.
-/
theorem putnam_1971_a2
    (P : Polynomial ℝ) :
    (P.eval 0 = 0 ∧ (∀ x : ℝ, P.eval (x^2 + 1) = (P.eval x)^2 + 1)) ↔ P ∈ putnam_1971_a2_solution := by
  constructor
  · rintro ⟨h0, hfe⟩
    have horbit :
        Set.Infinite {x : ℝ | P.eval x = Polynomial.eval x (Polynomial.X : Polynomial ℝ)} := by
      refine (infinite_range_of_injective putnam_1971_a2_orbit_strictMono.injective).mono ?_
      rintro x ⟨n, rfl⟩
      simpa using putnam_1971_a2_eval_orbit h0 hfe n
    have hP : P = Polynomial.X :=
      Polynomial.eq_of_infinite_eval_eq P Polynomial.X horbit
    simpa [putnam_1971_a2_solution] using hP
  · intro hPmem
    have hP : P = Polynomial.X := by
      simpa [putnam_1971_a2_solution] using hPmem
    subst P
    constructor
    · simp
    · intro x
      simp
