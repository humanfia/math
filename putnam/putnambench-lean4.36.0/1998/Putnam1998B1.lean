import Mathlib

open Set Function Metric

abbrev putnam_1998_b1_solution : ℝ := 6
-- 6
/--
Find the minimum value of \[\frac{(x+1/x)^6-(x^6+1/x^6)-2}{(x+1/x)^3+(x^3+1/x^3)}\] for $x>0$.
-/
theorem putnam_1998_b1
: sInf {((x + 1/x)^6 - (x^6 + 1/x^6) - 2)/((x + 1/x)^3 + (x^3 + 1/x^3)) | x > (0 : ℝ)} = putnam_1998_b1_solution :=
by
  rw [putnam_1998_b1_solution]
  refine IsLeast.csInf_eq ⟨⟨1, by norm_num, by norm_num⟩, ?_⟩
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hneq : x ≠ 0 := ne_of_gt hx
    have hval :
        ((x + 1 / x)^6 - (x^6 + 1 / x^6) - 2) /
            ((x + 1 / x)^3 + (x^3 + 1 / x^3)) =
          3 * (x + 1 / x) := by
      field_simp [hneq]
      ring
    rw [hval]
    have hsum : 2 ≤ x + 1 / x := by
      have hnonneg : 0 ≤ x + 1 / x - 2 := by
        have hident : x + 1 / x - 2 = (x - 1)^2 / x := by
          field_simp [hneq]
          ring
        rw [hident]
        exact div_nonneg (sq_nonneg (x - 1)) (le_of_lt hx)
      linarith
    nlinarith
