import Mathlib

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace Submission.Obl.br3_affine_subsequence_of_averaged_gradient

/-- Summable integral norms force almost everywhere convergence to zero. -/
theorem ae_tendsto_zero_of_summable_integral_norm {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : ℕ → X → ℝ} (hF : ∀ n, Integrable (F n) μ)
    (hsum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
  have heq (n : ℕ) : eLpNorm (F n) 1 μ = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
    simpa using MemLp.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (1 : ℝ≥0∞) ≠ 0) ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hF n))
  have hnorm : ∑' n, eLpNorm (F n) 1 μ ≠ ∞ := by
    simp_rw [heq]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by rfl : (1 : ℝ≥0∞) ≤ 1)
    hnorm] with x hx
  exact tendsto_zero_iff_norm_tendsto_zero.2 hx.tendsto_atTop_zero

/-- One positive vanishing scale sequence works for countably many integral errors. -/
theorem diagonal_ae_scales {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℝ → ℕ → X → ℝ)
    (hF : ∀ h, 0 < h → ∀ k, Integrable (F h k) μ)
    (hlim : ∀ k, Tendsto (fun h => ∫ x, ‖F h k x‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ h : ℕ → ℝ, (∀ l, 0 < h l) ∧ Tendsto h atTop (𝓝 0) ∧
      (∀ᵐ x ∂μ, ∀ k, Tendsto (fun l => F (h l) k x) atTop (𝓝 0)) := by
  have hex (l : ℕ) : ∃ r : ℝ, 0 < r ∧ r < (1 / 2 : ℝ) ^ l ∧
      ∀ k ≤ l, (∫ x, ‖F r k x‖ ∂μ) < (1 / 2 : ℝ) ^ l := by
    have herrors : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ k ∈ Finset.range (l + 1), (∫ x, ‖F r k x‖ ∂μ) < (1 / 2 : ℝ) ^ l := by
      apply (eventually_all_finset _).2
      intro k hk
      exact (hlim k).eventually (gt_mem_nhds (by positivity))
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < (1 / 2 : ℝ) ^ l :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, hs, he⟩ := (hpos.and (hsmall.and herrors)).exists
    exact ⟨r, hr, hs, fun k hk => he k (Finset.mem_range.2 (by omega))⟩
  choose h hpos hsmall herr using hex
  refine ⟨h, hpos, ?_, ?_⟩
  · exact squeeze_zero (fun l => (hpos l).le) (fun l => (hsmall l).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · apply ae_all_iff.2
    intro k
    apply ae_tendsto_zero_of_summable_integral_norm (fun l => hF (h l) (hpos l) k)
    rw [← summable_nat_add_iff k]
    apply Summable.of_nonneg_of_le (fun l => integral_nonneg (fun x => norm_nonneg _))
      (fun l => (herr (l + k) k (by omega)).le)
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp_injective (fun a b hab => Nat.add_right_cancel hab)

end Submission.Obl.br3_affine_subsequence_of_averaged_gradient
