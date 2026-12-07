import Mathlib

open  Real Equiv

-- Note: This strays from the problem statement due to the area formulas.
noncomputable abbrev putnam_1986_b1_solution : ℝ := 2 / 5
-- 2 / 5
/--
Inscribe a rectangle of base $b$ and height $h$ and an isosceles triangle of base $b$ (against a corresponding side of the rectangle and pointed in the other direction) in a circle of radius one. For what value of $h$ do the rectangle and triangle have the same area?
-/
theorem putnam_1986_b1
(b h : ℝ)
(hbh : b > 0 ∧ h > 0 ∧ b ^ 2 + h ^ 2 = 2 ^ 2)
(areaeq : b * h = 0.5 * b * (1 - h / 2))
: h = putnam_1986_b1_solution :=
by
  rw [putnam_1986_b1_solution]
  have hb_ne : b ≠ 0 := ne_of_gt hbh.1
  have h_area : h = 0.5 * (1 - h / 2) := by
    apply mul_left_cancel₀ hb_ne
    simpa [mul_assoc, mul_left_comm, mul_comm] using areaeq
  norm_num at h_area ⊢
  nlinarith
