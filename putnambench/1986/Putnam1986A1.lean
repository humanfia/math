import Mathlib

private lemma putnam_1986_a1_sq_le_nine {x : ℝ}
    (hx : x ^ 4 + 36 ≤ 13 * x ^ 2) :
    x ^ 2 ≤ 9 := by
  by_contra hle
  have hgt : 9 < x ^ 2 := lt_of_not_ge hle
  have hfactor_pos : 0 < (x ^ 2 - 4) * (x ^ 2 - 9) := by
    have hleft : 0 < x ^ 2 - 4 := by nlinarith
    have hright : 0 < x ^ 2 - 9 := by nlinarith
    exact mul_pos hleft hright
  have hfactor_nonpos : (x ^ 2 - 4) * (x ^ 2 - 9) ≤ 0 := by
    nlinarith [hx]
  linarith

private lemma putnam_1986_a1_bound {x : ℝ}
    (hx : x ^ 4 + 36 ≤ 13 * x ^ 2) :
    x ^ 3 - 3 * x ≤ 18 := by
  have hx_sq_le : x ^ 2 ≤ 9 := putnam_1986_a1_sq_le_nine hx
  have hx_le : x ≤ 3 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    norm_num
    exact hx_sq_le
  have hquad : 0 ≤ x ^ 2 + 3 * x + 6 := by
    nlinarith [sq_nonneg (2 * x + 3)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx_le) hquad]

noncomputable abbrev putnam_1986_a1_solution : ℝ := 18
-- 18
/--
Find, with explanation, the maximum value of $f(x)=x^3-3x$ on the set of all real numbers $x$ satisfying $x^4+36 \leq 13x^2$.
-/
theorem putnam_1986_a1
    (S : Set ℝ) (f : ℝ → ℝ)
    (hS : S = {x : ℝ | x ^ 4 + 36 ≤ 13 * x ^ 2})
    (hf : f = fun x ↦ x ^ 3 - 3 * x) :
    IsGreatest
    {f x | x ∈ S}
    putnam_1986_a1_solution :=
by
  rw [putnam_1986_a1_solution]
  constructor
  · refine ⟨3, ?_, ?_⟩
    · rw [hS]
      norm_num
    · rw [hf]
      norm_num
  · rintro y ⟨x, hxS, rfl⟩
    rw [hf]
    apply putnam_1986_a1_bound
    simpa [hS] using hxS
