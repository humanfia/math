import Mathlib

open Polynomial

-- Note: The actual problem asks to "find" such polynomials as well - but the solution does not give a set of all possible solutions. Hence, we would need to do the analysis ourselves, the following formalization should work.
abbrev putnam_1999_a1_solution : Prop := True
-- True
/--
Find polynomials $f(x)$,$g(x)$, and $h(x)$, if they exist, such that for all $x$, \[|f(x)|-|g(x)|+h(x) = \begin{cases} -1 & \mbox{if $x<-1$} \\3x+2 & \mbox{if $-1 \leq x \leq 0$} \\-2x+2 & \mbox{if $x>0$.}\end{cases}\]?
-/
theorem putnam_1999_a1
: putnam_1999_a1_solution ↔ ∃ f g h : Polynomial ℝ, ∀ x : ℝ, |f.eval x| - |g.eval x| + h.eval x = if x < -1 then -1 else (if (x ≤ 0) then 3 * x + 2 else -2 * x + 2) :=
by
  constructor
  · intro _
    refine ⟨C (3 / 2 : ℝ) * (X + C 1),
      C (5 / 2 : ℝ) * X,
      -X + C (1 / 2 : ℝ), ?_⟩
    intro x
    by_cases hx : x < -1
    · have hx1_neg : x + 1 < 0 := by linarith
      have hx_neg : x < 0 := by linarith
      simp [hx, abs_mul, abs_of_neg hx1_neg, abs_of_neg hx_neg]
      ring
    · by_cases hx0 : x ≤ 0
      · have hx1_nonneg : 0 ≤ x + 1 := by linarith
        simp [hx, hx0, abs_mul, abs_of_nonneg hx1_nonneg, abs_of_nonpos hx0]
        ring
      · have hx_pos : 0 < x := by linarith
        have hx1_pos : 0 < x + 1 := by linarith
        simp [hx, hx0, abs_mul, abs_of_pos hx1_pos, abs_of_pos hx_pos]
        ring
  · intro _
    trivial
