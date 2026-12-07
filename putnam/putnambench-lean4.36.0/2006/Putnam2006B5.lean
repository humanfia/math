import Mathlib

open Set
open MeasureTheory

noncomputable abbrev putnam_2006_b5_solution : ℝ := 1 / 16
-- 1 / 16

private lemma putnam_2006_b5_square_identity (x fx : ℝ) :
    x ^ 2 * fx - x * fx ^ 2 = x ^ 3 / 4 - x * (fx - x / 2) ^ 2 := by
  ring

private lemma putnam_2006_b5_integral_x_cube_div_four :
    (∫ x in (0 : ℝ)..1, x ^ 3 / 4) = (1 : ℝ) / 16 := by
  norm_num [integral_pow]

private lemma putnam_2006_b5_value (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, x ^ 2 * f x) - (∫ x in (0 : ℝ)..1, x * (f x) ^ 2) =
      (1 : ℝ) / 16 - ∫ x in (0 : ℝ)..1, x * (f x - x / 2) ^ 2 := by
  have hleft_int : IntervalIntegrable (fun x : ℝ => x ^ 2 * f x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun_prop
  have hright_int : IntervalIntegrable (fun x : ℝ => x * (f x) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun_prop
  have hcube_int : IntervalIntegrable (fun x : ℝ => x ^ 3 / 4) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    fun_prop
  have hsq_int : IntervalIntegrable (fun x : ℝ => x * (f x - x / 2) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (continuousOn_id' _).mul ((hf.sub ((continuousOn_id' _).div_const 2)).pow 2)
  calc
    (∫ x in (0 : ℝ)..1, x ^ 2 * f x) - (∫ x in (0 : ℝ)..1, x * (f x) ^ 2)
        = ∫ x in (0 : ℝ)..1, (x ^ 2 * f x - x * (f x) ^ 2) := by
            exact (intervalIntegral.integral_sub hleft_int hright_int).symm
    _ = ∫ x in (0 : ℝ)..1, (x ^ 3 / 4 - x * (f x - x / 2) ^ 2) := by
            apply intervalIntegral.integral_congr
            intro x _
            exact putnam_2006_b5_square_identity x (f x)
    _ = (∫ x in (0 : ℝ)..1, x ^ 3 / 4) -
          ∫ x in (0 : ℝ)..1, x * (f x - x / 2) ^ 2 := by
            exact intervalIntegral.integral_sub hcube_int hsq_int
    _ = (1 : ℝ) / 16 - ∫ x in (0 : ℝ)..1, x * (f x - x / 2) ^ 2 := by
            rw [putnam_2006_b5_integral_x_cube_div_four]

/--
For each continuous function $f: [0,1] \to \mathbb{R}$, let $I(f) = \int_0^1 x^2 f(x)\,dx$ and $J(x) = \int_0^1 x \left(f(x)\right)^2\,dx$. Find the maximum value of $I(f) - J(f)$ over all such functions $f$.
-/
theorem putnam_2006_b5
  (I J : (ℝ → ℝ) → ℝ)
  (hI : I = fun f ↦ ∫ x in (0)..1, x ^ 2 * (f x))
  (hJ : J = fun f ↦ ∫ x in (0)..1, x * (f x) ^ 2) :
  IsGreatest
    {y | ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ I f - J f = y}
    putnam_2006_b5_solution :=
by
  constructor
  · have hf : ContinuousOn (fun x : ℝ => x / 2) (Icc (0 : ℝ) 1) := by
      fun_prop
    refine ⟨fun x : ℝ => x / 2, hf, ?_⟩
    rw [hI, hJ]
    simpa [putnam_2006_b5_solution] using
      putnam_2006_b5_value (fun x : ℝ => x / 2) hf
  · intro y hy
    rcases hy with ⟨f, hf, hy_eq⟩
    rw [← hy_eq, hI, hJ]
    rw [putnam_2006_b5_value f hf]
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, x * (f x - x / 2) ^ 2 := by
      apply intervalIntegral.integral_nonneg zero_le_one
      intro x hx
      exact mul_nonneg hx.1 (sq_nonneg _)
    unfold putnam_2006_b5_solution
    linarith
