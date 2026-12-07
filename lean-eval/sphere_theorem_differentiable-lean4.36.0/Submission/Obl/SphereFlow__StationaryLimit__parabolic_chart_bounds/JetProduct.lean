import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.BootstrapAlgebra

/-! Differential estimates for a product of consecutive squared jets. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

theorem principalL_mul {Ω : Set R2} (hΩ : IsOpen Ω) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {z : R2} (hz : z ∈ Ω) (a : Fin 2 → Fin 2 → R2 → ℝ) :
    principalL a (fun y => f y * g y) z =
      f z * principalL a g z + g z * principalL a f z +
        principalG a f g z + principalG a g f z := by
  unfold principalL principalG
  simp only [pd_pd_mul hΩ hf hg hz, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem principalG_abs_bound {a : Fin 2 → Fin 2 → R2 → ℝ} {f g : R2 → ℝ}
    {z : R2} {B U V : ℝ} (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (ha : ∀ i j, |a i j z| ≤ B)
    (hf : ∀ i, |pd (eb i) f z| ≤ U) (hg : ∀ i, |pd (eb i) g z| ≤ V) :
    |principalG a f g z| ≤ 4 * B * U * V := by
  unfold principalG
  calc
    _ ≤ ∑ i, ∑ j, |a i j z * pd (eb i) f z * pd (eb j) g z| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, B * U * V := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (ha i j) (hf i) (abs_nonneg _) hB) (hg j)
        (abs_nonneg _) (mul_nonneg hB hU)
    _ = _ := by simp; ring

theorem abs_pd_hs2_le {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (n : ℕ) (i : Fin 2) :
    |pd (eb i) (hs2 n f) z| ≤ 2 * Real.sqrt (hs2 n f z) * Real.sqrt (hs2 (n + 1) f z) := by
  have hsingle : pd (eb i) (hs2 n f) z ^ 2 ≤ ∑ j : Fin 2, pd (eb j) (hs2 n f) z ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 2 => pd (eb j) (hs2 n f) z ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq := hsingle.trans (gradient_hs2_sq_le hΩ hf hz n)
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2 * Real.sqrt (hs2 n f z) *
    Real.sqrt (hs2 (n + 1) f z) by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hs2_nonneg _ _ _),
    Real.sq_sqrt (hs2_nonneg _ _ _)]
  norm_num
  exact hsq

/-- A bounded lower jet controls the cross term in the Bernstein product. -/
theorem principalG_adjacent_jets {Ω : Set R2} (hΩ : IsOpen Ω) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : R2} (hz : z ∈ Ω) (n : ℕ)
    (a : Fin 2 → Fin 2 → R2 → ℝ) {B M : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i j, |a i j z| ≤ B) (hM : hs2 n f z ≤ M) :
    |principalG a (hs2 n f) (hs2 (n + 1) f) z| +
      |principalG a (hs2 (n + 1) f) (hs2 n f) z| ≤
      32 * B * Real.sqrt M * hs2 (n + 1) f z * Real.sqrt (hs2 (n + 2) f z) := by
  have hp := principalG_abs_bound hB (by positivity) (by positivity) ha
    (abs_pd_hs2_le hΩ hf hz n) (abs_pd_hs2_le hΩ hf hz (n + 1))
  have hq := principalG_abs_bound hB (by positivity) (by positivity) ha
    (abs_pd_hs2_le hΩ hf hz (n + 1)) (abs_pd_hs2_le hΩ hf hz n)
  have he : (4 * B * (2 * Real.sqrt (hs2 n f z) * Real.sqrt (hs2 (n + 1) f z)) *
      (2 * Real.sqrt (hs2 (n + 1) f z) * Real.sqrt (hs2 (n + 2) f z))) +
      (4 * B * (2 * Real.sqrt (hs2 (n + 1) f z) * Real.sqrt (hs2 (n + 2) f z)) *
      (2 * Real.sqrt (hs2 n f z) * Real.sqrt (hs2 (n + 1) f z))) =
      32 * B * Real.sqrt (hs2 n f z) * hs2 (n + 1) f z * Real.sqrt (hs2 (n + 2) f z) := by
    calc _ = 32 * B * Real.sqrt (hs2 n f z) * Real.sqrt (hs2 (n + 1) f z) ^ 2 *
        Real.sqrt (hs2 (n + 2) f z) := by ring
         _ = _ := by rw [Real.sq_sqrt (hs2_nonneg _ _ _)]
  have hpq := add_le_add hp hq
  rw [he] at hpq
  refine hpq.trans ?_
  have hmul := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM)
    (show 0 ≤ 32 * B * hs2 (n + 1) f z * Real.sqrt (hs2 (n + 2) f z) by
      have := hs2_nonneg (n + 1) f z; positivity)
  nlinarith only [hmul]

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
