import Mathlib

/-!
# Left Riemann sums of a continuous function on `[0, 1]`
-/

open Filter Topology Set MeasureTheory

namespace Submission.Obl.hs304_smooth_identity_chart

/-- Left Riemann sums of a continuous function on `[0, 1]` converge to its integral. -/
theorem tendsto_riemann_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf : Continuous f) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (k / n)) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, f s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn f (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnη : 1 / (n : ℝ) < η := by
    rw [div_lt_iff₀ hn0]
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hη] at hN
    nlinarith
  set a : ℕ → ℝ := fun k => (k : ℝ) / n with ha
  have hsplit : ∫ s in (0 : ℝ)..1, f s = ∑ k ∈ Finset.range n, ∫ s in a k..a (k + 1), f s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := a)]
    · simp [ha, hn0.ne']
    · intro k _; exact hf.intervalIntegrable _ _
  have hterm : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, f (k / n) =
      ∑ k ∈ Finset.range n, ∫ _ in a k..a (k + 1), f (a k) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const]
    congr 1
    simp only [ha]; push_cast; field_simp; ring
  rw [dist_eq_norm, hsplit, hterm, ← Finset.sum_sub_distrib]
  have hbound : ∀ k ∈ Finset.range n,
      ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ s in a k..a (k + 1), f s‖ ≤ ε / 2 * (1 / n) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have hlt : a k ≤ a (k + 1) := by
      simp only [ha]; gcongr; simp
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
    have hdiff : a (k + 1) - a k = 1 / n := by
      simp only [ha]; push_cast; field_simp; ring
    have hlen : |a (k + 1) - a k| = 1 / n := by
      rw [hdiff, abs_of_pos (by positivity)]
    rw [← hlen]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hlt] at hs
    have hk0 : 0 ≤ a k := by simp only [ha]; positivity
    have hk1 : a (k + 1) ≤ 1 := by
      simp only [ha]; rw [div_le_one hn0]; exact_mod_cast hk'
    have hmem1 : a k ∈ Icc (0 : ℝ) 1 := ⟨hk0, by linarith [hs.1, hs.2]⟩
    have hmem2 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : dist (a k) s < η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    have := hη' (a k) hmem1 s hmem2 hd
    rw [dist_eq_norm] at this
    exact this.le
  calc ‖∑ k ∈ Finset.range n,
        ((∫ _ in a k..a (k + 1), f (a k)) - ∫ s in a k..a (k + 1), f s)‖
      ≤ ∑ k ∈ Finset.range n,
        ‖(∫ _ in a k..a (k + 1), f (a k)) - ∫ s in a k..a (k + 1), f s‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε / 2 * (1 / n) := Finset.sum_le_sum hbound
    _ = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self hε

end Submission.Obl.hs304_smooth_identity_chart
