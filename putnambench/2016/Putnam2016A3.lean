import Mathlib

open Polynomial Filter Topology Real Set Nat MeasureTheory

noncomputable abbrev putnam_2016_a3_solution : ℝ := 3 * Real.pi / 8
-- 3 * Real.pi / 8

private noncomputable def putnam_2016_a3_integrand (x : ℝ) : ℝ :=
  3 * Real.pi / 8 + (-1 / 2) * arctan (2 * x - 1) +
    (1 / 2) * arctan x + (-1 / 2) * arctan (1 - x)

private lemma putnam_2016_a3_arctan_ratio (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    arctan ((1 - x) / x) = Real.pi / 4 - arctan (2 * x - 1) := by
  have hmul : ((1 - x) / x) * (2 * x - 1) < 1 := by
    rw [div_mul_eq_mul_div]
    rw [div_lt_iff₀ hx0]
    nlinarith [sq_nonneg (2 * x - 1)]
  have hden : 1 - ((1 - x) / x) * (2 * x - 1) ≠ 0 := by
    linarith
  have hnumden : ((1 - x) / x) + (2 * x - 1) =
      1 - ((1 - x) / x) * (2 * x - 1) := by
    field_simp [ne_of_gt hx0]
    ring
  have harg : (((1 - x) / x) + (2 * x - 1)) /
      (1 - ((1 - x) / x) * (2 * x - 1)) = 1 := by
    rw [hnumden, div_self hden]
  have h := Real.arctan_add (x := (1 - x) / x) (y := 2 * x - 1) hmul
  rw [harg, Real.arctan_one] at h
  linarith

private lemma putnam_2016_a3_arctan_mobius (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    arctan (1 - 1 / x) = arctan (2 * x - 1) - Real.pi / 4 := by
  have harg : 1 - 1 / x = -((1 - x) / x) := by
    field_simp [ne_of_gt hx0]
    ring
  rw [harg, Real.arctan_neg, putnam_2016_a3_arctan_ratio x hx0 hx1]
  ring

private lemma putnam_2016_a3_arctan_inv_one_sub (x : ℝ) (hx1 : x < 1) :
    arctan (1 / (1 - x)) = Real.pi / 2 - arctan (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  simpa [one_div] using Real.arctan_inv_of_pos hpos

private lemma putnam_2016_a3_pointwise
    (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, x ≠ 0 → f x + f (1 - 1 / x) = arctan x)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    f x = putnam_2016_a3_integrand x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h1x_ne : 1 - x ≠ 0 := by linarith
  have hxsub_ne : x - 1 ≠ 0 := by linarith
  have hA_ne : 1 - 1 / x ≠ 0 := by
    intro h
    field_simp [hx_ne] at h
    linarith
  have hB_ne : 1 / (1 - x) ≠ 0 := one_div_ne_zero h1x_ne
  have hAB : 1 - 1 / (1 - 1 / x) = 1 / (1 - x) := by
    field_simp [hx_ne, hA_ne, h1x_ne, hxsub_ne]
    ring
  have hBx : 1 - 1 / (1 / (1 - x)) = x := by
    field_simp [h1x_ne]
    ring
  have h1 := hf x hx_ne
  have h2 := hf (1 - 1 / x) hA_ne
  have h3 := hf (1 / (1 - x)) hB_ne
  rw [hAB] at h2
  rw [hBx] at h3
  have hfx : f x = (arctan x - arctan (1 - 1 / x) + arctan (1 / (1 - x))) / 2 := by
    linarith
  rw [hfx]
  unfold putnam_2016_a3_integrand
  rw [putnam_2016_a3_arctan_mobius x hx0 hx1,
    putnam_2016_a3_arctan_inv_one_sub x hx1]
  ring

private lemma putnam_2016_a3_integral_odd_atan :
    (∫ x in (-1 : ℝ)..1, arctan x) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (f := fun x : ℝ => arctan x) (a := (-1 : ℝ)) (b := (1 : ℝ))
  have h' : -(∫ x in (-1 : ℝ)..1, arctan x) = ∫ x in (-1 : ℝ)..1, arctan x := by
    simpa [Real.arctan_neg] using h
  linarith

private lemma putnam_2016_a3_integral_value :
    (∫ x in (0 : ℝ)..1, putnam_2016_a3_integrand x) = putnam_2016_a3_solution := by
  have hconst : IntervalIntegrable (fun _ : ℝ => 3 * Real.pi / 8) volume (0 : ℝ) 1 :=
    continuous_const.intervalIntegrable _ _
  have hcenter :
      IntervalIntegrable (fun x : ℝ => (-1 / 2 : ℝ) * arctan (2 * x - 1))
        volume (0 : ℝ) 1 := by
    exact ((continuous_arctan.comp (by fun_prop : Continuous fun x : ℝ => 2 * x - 1))
      |>.intervalIntegrable (0 : ℝ) 1).const_mul _
  have hatan : IntervalIntegrable (fun x : ℝ => (1 / 2 : ℝ) * arctan x) volume (0 : ℝ) 1 := by
    exact (continuous_arctan.intervalIntegrable (0 : ℝ) 1).const_mul _
  have hreflect :
      IntervalIntegrable (fun x : ℝ => (-1 / 2 : ℝ) * arctan (1 - x))
        volume (0 : ℝ) 1 := by
    exact ((continuous_arctan.comp (by fun_prop : Continuous fun x : ℝ => 1 - x))
      |>.intervalIntegrable (0 : ℝ) 1).const_mul _
  unfold putnam_2016_a3_integrand putnam_2016_a3_solution
  rw [intervalIntegral.integral_add ((hconst.add hcenter).add hatan) hreflect]
  rw [intervalIntegral.integral_add (hconst.add hcenter) hatan]
  rw [intervalIntegral.integral_add hconst hcenter]
  simp
  norm_num
  exact putnam_2016_a3_integral_odd_atan

/--
Suppose that $f$ is a function from $\mathbb{R}$ to $\mathbb{R}$ such that
\[
f(x) + f\left( 1 - \frac{1}{x} \right) = \arctan x
\]
for all real $x \neq 0$. (As usual, $y = \arctan x$ means $-\pi/2 < y < \pi/2$ and $\tan y = x$.) Find
\[
\int_0^1 f(x)\,dx.
\]
-/
theorem putnam_2016_a3
(f : ℝ → ℝ)
(hf : ∀ x : ℝ, x ≠ 0 → f x + f (1 - 1 / x) = arctan x)
: (∫ x in (0)..1, f x = putnam_2016_a3_solution) :=
by
  rw [intervalIntegral.integral_congr_ae (f := f) (g := putnam_2016_a3_integrand) ?_]
  exact putnam_2016_a3_integral_value
  have h_ne_one : ∀ᵐ x : ℝ, x ≠ 1 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h_ne_one] with x hxne hxI
  have hxI' : x ∈ Ioc (0 : ℝ) 1 := by
    simpa [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hxI
  have hx0 : 0 < x := hxI'.1
  have hx1 : x < 1 := lt_of_le_of_ne hxI'.2 hxne
  exact putnam_2016_a3_pointwise f hf hx0 hx1
