import Mathlib

open Set Filter Topology

abbrev putnam_1988_b2_solution : Prop := True
-- True
/--
Prove or disprove: If $x$ and $y$ are real numbers with $y \geq 0$ and $y(y+1) \leq (x+1)^2$, then $y(y-1) \leq x^2$.
-/
theorem putnam_1988_b2
: (∀ x y : ℝ, (y ≥ 0 ∧ y * (y + 1) ≤ (x + 1) ^ 2) → (y * (y - 1) ≤ x ^ 2)) ↔ putnam_1988_b2_solution :=
by
  simp [putnam_1988_b2_solution]
  intro x y hy0 hle
  by_contra hnot
  have hB : x ^ 2 < y * (y - 1) := by nlinarith
  have hxlt : x < y - (1 : ℝ) / 2 := by
    by_contra hxnot
    have hxge := le_of_not_gt hxnot
    nlinarith [sq_nonneg (x - (y - (1 : ℝ) / 2))]
  nlinarith
