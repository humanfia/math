import Mathlib

open MeasureTheory Filter Topology

namespace Submission.Obl.Root

/-- A common integrable bound turns convergence on a measurable exhaustion into
convergence of the full nonnegative integrals. -/
theorem tendsto_integral_zero_of_exhaustion
    {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter α}
    {f : α → Ω → ℝ} {bound : Ω → ℝ} {S : ℕ → Set Ω}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf0 : ∀ n x, 0 ≤ f n x) (hbound : ∀ n x, f n x ≤ bound x)
    (hb : Integrable bound μ) (hS : ∀ r, MeasurableSet (S r))
    (hmono : Monotone S) (hcover : (⋃ r, S r) = Set.univ)
    (hloc : ∀ r, Tendsto (fun n => ∫ x in S r, f n x ∂μ) l (𝓝 0)) :
    (∀ n, Integrable (f n) μ) ∧ Tendsto (fun n => ∫ x, f n x ∂μ) l (𝓝 0) := by
  have hi (n : α) : Integrable (f n) μ := by
    apply hb.mono' (hf n)
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n x)]
      exact hbound n x
  have he : (⋂ r, (S r)ᶜ) = ∅ := by rw [← Set.compl_iUnion, hcover, Set.compl_univ]
  have ht : Tendsto (fun r => ∫ x in (S r)ᶜ, bound x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (fun r => (hS r).compl)
      (fun i j hij => Set.compl_subset_compl.2 (hmono hij)) ⟨0, hb.restrict⟩
    simpa [he] using h
  refine ⟨hi, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun n => ha.trans_le (integral_nonneg (hf0 n))
  intro ε hε
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [(hloc r).eventually (gt_mem_nhds (half_pos hε))] with n hn
  have htail : (∫ x in (S r)ᶜ, f n x ∂μ) ≤ ∫ x in (S r)ᶜ, bound x ∂μ :=
    setIntegral_mono (hi n).restrict hb.restrict (hbound n)
  rw [← integral_add_compl (hS r) (hi n)]
  linarith

end Submission.Obl.Root
