import Mathlib

open Metric Set EuclideanGeometry Filter Topology

/--
Suppose $(x_n)$ is a sequence such that $\lim_{n \to \infty} (x_n - x_{n-2} = 0$. Prove that $\lim_{n \to \infty} \frac{x_n - x_{n-1}}{n} = 0$.
-/
theorem putnam_1970_a4
(x : ℕ → ℝ)
(hxlim : Tendsto (fun n => x (n+2) - x n) atTop (𝓝 0))
: Tendsto (fun n => (x (n+1) - x (n))/(n+1)) atTop (𝓝 0) :=
by
  let a : ℕ → ℝ := fun n => x (n + 2) - x n
  let y : ℕ → ℝ := fun n => x (n + 1) - x n
  have hy_bound : ∀ n : ℕ, ‖y n‖ ≤ ‖y 0‖ + ∑ k ∈ Finset.range n, ‖a k‖ := by
    intro n
    induction n with
    | zero =>
        simp [y]
    | succ n ih =>
        have hy_rec : y (n + 1) = a n - y n := by
          simp [a, y]
        calc
          ‖y (n + 1)‖ = ‖a n - y n‖ := by rw [hy_rec]
          _ ≤ ‖a n‖ + ‖y n‖ := norm_sub_le _ _
          _ ≤ ‖a n‖ + (‖y 0‖ + ∑ k ∈ Finset.range n, ‖a k‖) :=
            add_le_add_right ih _
          _ = ‖y 0‖ + ∑ k ∈ Finset.range (n + 1), ‖a k‖ := by
            rw [Finset.sum_range_succ]
            ring
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    simpa [a] using hxlim
  have hnorma : Tendsto (fun n : ℕ => ‖a n‖) atTop (𝓝 0) := by
    simpa using ha_tendsto.norm
  have havg : Tendsto
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ k ∈ Finset.range (n + 1), ‖a k‖)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hnorma.cesaro.comp (tendsto_add_atTop_nat 1)
  have hconst : Tendsto (fun n : ℕ => ‖y 0‖ / (((n + 1 : ℕ) : ℝ))) atTop
      (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat ‖y 0‖).comp (tendsto_add_atTop_nat 1)
  have hsumdiv : Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), ‖a k‖) /
        (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using havg
  have hupper : Tendsto
      (fun n : ℕ => (‖y 0‖ + ∑ k ∈ Finset.range (n + 1), ‖a k‖) /
        (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [add_div] using hconst.add hsumdiv
  have hnorm_bound : ∀ n : ℕ,
      ‖y n / (((n + 1 : ℕ) : ℝ))‖ ≤
        (‖y 0‖ + ∑ k ∈ Finset.range (n + 1), ‖a k‖) /
          (((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hdenpos : 0 < (n : ℝ) + 1 := by positivity
    have hdennonneg : 0 ≤ (((n + 1 : ℕ) : ℝ)) := by positivity
    have hsumle :
        ∑ k ∈ Finset.range n, ‖a k‖ ≤ ∑ k ∈ Finset.range (n + 1), ‖a k‖ := by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (norm_nonneg (a n))
    calc
      ‖y n / (((n + 1 : ℕ) : ℝ))‖ = ‖y n‖ / (((n + 1 : ℕ) : ℝ)) := by
        rw [norm_div]
        simp [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, abs_of_pos hdenpos]
      _ ≤ (‖y 0‖ + ∑ k ∈ Finset.range n, ‖a k‖) /
          (((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (hy_bound n) hdennonneg
      _ ≤ (‖y 0‖ + ∑ k ∈ Finset.range (n + 1), ‖a k‖) /
          (((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (add_le_add_right hsumle _) hdennonneg
  have hgoal : Tendsto (fun n : ℕ => y n / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    squeeze_zero_norm hnorm_bound hupper
  simpa [y] using hgoal
