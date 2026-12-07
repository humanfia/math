import Mathlib

/--
Prove that $$\frac{22}{7} - \pi = \int_{0}^{1} \frac{x^4(1 - x)^4}{1 + x^2} dx$$.
-/
theorem putnam_1968_a1
: 22/7 - Real.pi = ∫ x in (0)..1, x^4 * (1 - x)^4 / (1 + x^2) :=
by
  let F : ℝ → ℝ :=
    fun y => y^7 / 7 - (2 / 3) * y^6 + y^5 - (4 / 3) * y^3 + 4 * y - 4 * Real.arctan y
  have hden : ∀ x : ℝ, 1 + x^2 ≠ 0 := by
    intro x
    nlinarith [sq_nonneg x]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (x^4 * (1 - x)^4 / (1 + x^2)) x := by
    intro x _
    have hne : 1 + x^2 ≠ 0 := hden x
    have h1 : HasDerivAt (fun y : ℝ => y^7 / 7) (x^6) x := by
      convert ((hasDerivAt_pow 7 x).div_const 7) using 1
      all_goals (norm_num <;> ring)
    have h2 : HasDerivAt (fun y : ℝ => (2 / 3) * y^6) (4 * x^5) x := by
      convert (HasDerivAt.const_mul (2 / 3 : ℝ) (hasDerivAt_pow 6 x)) using 1
      all_goals (norm_num <;> ring)
    have h3 : HasDerivAt (fun y : ℝ => y^5) (5 * x^4) x := by
      convert (hasDerivAt_pow 5 x) using 1
      all_goals (norm_num <;> ring)
    have h4 : HasDerivAt (fun y : ℝ => (4 / 3) * y^3) (4 * x^2) x := by
      convert (HasDerivAt.const_mul (4 / 3 : ℝ) (hasDerivAt_pow 3 x)) using 1
      all_goals (norm_num <;> ring)
    have h5 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
      simpa using (HasDerivAt.const_mul (4 : ℝ) (hasDerivAt_id x))
    have h6 : HasDerivAt (fun y : ℝ => 4 * Real.arctan y) (4 * (1 / (1 + x^2))) x := by
      simpa using (HasDerivAt.const_mul (4 : ℝ) (Real.hasDerivAt_arctan x))
    have hpoly : HasDerivAt F
        (x^6 - 4*x^5 + 5*x^4 - 4*x^2 + 4 - 4 * (1 / (1 + x^2))) x := by
      exact (((((h1.sub h2).add h3).sub h4).add h5).sub h6)
    convert hpoly using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => x^4 * (1 - x)^4 / (1 + x^2)) MeasureTheory.volume (0 : ℝ) 1 := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuous_id.pow 4).mul ((continuous_const.sub continuous_id).pow 4)).continuousOn
    · exact (continuous_const.add (continuous_id.pow 2)).continuousOn
    · intro x _
      exact hden x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  norm_num [F, Real.arctan_one]
  ring
