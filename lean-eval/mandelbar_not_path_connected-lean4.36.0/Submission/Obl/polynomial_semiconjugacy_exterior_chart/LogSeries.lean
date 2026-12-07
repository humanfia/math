import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function Metric

namespace Submission.Obl.polynomial_semiconjugacy_exterior_chart

noncomputable def logSeries (q : ℂ) (f L : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n + 1) * L (f^[n] z)

lemma logSeries_summable {q : ℂ} {f L : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
    (hq : ‖q‖ < 1) (hf : MapsTo f U U) (hL : ∀ z ∈ U, ‖L z‖ ≤ M)
    {z : ℂ} (hz : z ∈ U) : Summable (fun n : ℕ => q ^ (n + 1) * L (f^[n] z)) := by
  have hs : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) * M) :=
    (by
      have hs := (summable_geometric_of_norm_lt_one (x := ‖q‖)
        (by simpa only [norm_norm] using hq)).mul_right (‖q‖ * M)
      simpa only [pow_succ, mul_assoc] using hs)
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hL _ (hf.iterate n hz)) (pow_nonneg (norm_nonneg _) _)

lemma differentiableOn_logSeries {q : ℂ} {f L : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
    (hq : ‖q‖ < 1) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hm : MapsTo f U U) (hL : DifferentiableOn ℂ L U)
    (hLb : ∀ z ∈ U, ‖L z‖ ≤ M) : DifferentiableOn ℂ (logSeries q f L) U := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (u := fun n : ℕ => ‖q‖ ^ (n + 1) * M)
  · exact (by
      have hs := (summable_geometric_of_norm_lt_one (x := ‖q‖)
        (by simpa only [norm_norm] using hq)).mul_right (‖q‖ * M)
      simpa only [pow_succ, mul_assoc] using hs)
  · intro n
    exact (hL.comp (hf.iterate hm n) (hm.iterate n)).const_mul _
  · exact hU
  · intro n z hz
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hLb _ (hm.iterate n hz)) (pow_nonneg (norm_nonneg _) _)

lemma logSeries_equation {q : ℂ} {f L : ℂ → ℂ} {U : Set ℂ} {M : ℝ}
    (hq : ‖q‖ < 1) (hf : MapsTo f U U) (hL : ∀ z ∈ U, ‖L z‖ ≤ M)
    {z : ℂ} (hz : z ∈ U) :
    logSeries q f L z = q * (L z + logSeries q f L (f z)) := by
  unfold logSeries
  rw [(logSeries_summable hq hf hL hz).tsum_eq_zero_add]
  simp only [zero_add, pow_one, iterate_zero, id_eq]
  rw [mul_add, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [iterate_succ_apply, pow_succ]
  ring

lemma logSeries_zero {q : ℂ} {f L : ℂ → ℂ} (hf : f 0 = 0) (hL : L 0 = 0) :
    logSeries q f L 0 = 0 := by
  have hn : ∀ n : ℕ, f^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, hf]
  simp [logSeries, hn, hL]

end Submission.Obl.polynomial_semiconjugacy_exterior_chart
