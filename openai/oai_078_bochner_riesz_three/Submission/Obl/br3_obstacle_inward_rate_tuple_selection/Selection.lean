import Mathlib

/-! Adapted from this LOT tree, obligation o104, session x0377,
`Submission/Obl/br3_obstacle_plane_certificate_exclusion/Selection.lean`,
commit 09309710443136c8047e9dffb03efb6bd25b5ba5. -/

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter Set MeasureTheory
open scoped Topology

/-- A small mean and a small nonnegative error have a common good sample. The
predicate can include any almost everywhere rate laws and bounds. -/
theorem exists_good_sample {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {f e : α → ℝ} {P : α → Prop} {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hf : Integrable f μ) (he : Integrable e μ)
    (hgood : ∀ᵐ x ∂μ, P x ∧ -M ≤ f x ∧ 0 ≤ e x)
    (hfmean : (∫ x, f x ∂μ) ≤ ε / 2)
    (hemean : (∫ x, e x ∂μ) ≤ ε ^ 2 / (2 * (M + 1))) :
    ∃ x, P x ∧ f x ≤ ε ∧ e x ≤ ε := by
  let c : ℝ := (M + 1) / ε
  have hc : 0 < c := div_pos (by linarith) hε
  have hcε : c * ε = M + 1 := div_mul_cancel₀ _ hε.ne'
  have hint : (∫ x, (f x + c * e x) ∂μ) ≤ ε := by
    rw [integral_add hf (he.const_mul c), integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hemean hc.le
    have heq : c * (ε ^ 2 / (2 * (M + 1))) = ε / 2 := by
      dsimp [c]
      field_simp
    rw [heq] at hmul
    linarith
  obtain ⟨x, hx, hxf⟩ := exists_notMem_null_le_integral
    (hf.add (he.const_mul c)) (ae_iff.mp hgood)
  change f x + c * e x ≤ ∫ y, (f y + c * e y) ∂μ at hxf
  have hgoodx : P x ∧ -M ≤ f x ∧ 0 ≤ e x := by simpa using hx
  refine ⟨x, hgoodx.1, ?_, ?_⟩
  · have := mul_nonneg hc.le hgoodx.2.2
    linarith [hxf.trans hint]
  · have hcx : c * e x ≤ M + ε := by linarith [hxf.trans hint, hgoodx.2.1]
    have : c * e x ≤ c * ε := by linarith
    exact (mul_le_mul_iff_right₀ hc).mp this

/-- Approximate sign and trace conditions on a compact set have an exact limit. -/
theorem exists_compact_limit {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {C : Set E} {f e : E → ℝ} (hC : IsCompact C)
    (hf : ContinuousOn f C) (he : ContinuousOn e C)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ x ∈ C, f x ≤ ε ∧ |e x| ≤ ε) :
    ∃ x ∈ C, f x ≤ 0 ∧ e x = 0 := by
  have hε (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  choose x hx hfε heε using fun n => happrox _ (hε n)
  obtain ⟨x₀, hx₀, σ, hσ, hxlim⟩ := hC.tendsto_subseq hx
  have hεlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have hf' : Tendsto (fun n => f (x (σ n))) atTop (𝓝 (f x₀)) :=
    (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Eventually.of_forall fun n => hx (σ n)⟩)
  have he' : Tendsto (fun n => |e (x (σ n))|) atTop (𝓝 |e x₀|) :=
    ((he x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxlim, Eventually.of_forall fun n => hx (σ n)⟩)).abs
  refine ⟨x₀, hx₀, le_of_tendsto_of_tendsto hf' hεlim
    (Eventually.of_forall fun n => hfε (σ n)), ?_⟩
  have : |e x₀| ≤ 0 := le_of_tendsto_of_tendsto he' hεlim
    (Eventually.of_forall fun n => heε (σ n))
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))

/-- Compact tuple selection from a mean sign and a vanishing nonnegative trace
error. No weak convergence of probability measures is required. -/
theorem exists_compact_point_of_mean_limits {E α : Type*}
    [TopologicalSpace E] [FirstCountableTopology E] [MeasurableSpace α]
    {C : Set E} (hC : IsCompact C) {f e : E → ℝ}
    (hf : ContinuousOn f C) (he : ContinuousOn e C)
    {M : ℝ} (hM : 0 ≤ M) (hfbound : ∀ y ∈ C, -M ≤ f y)
    (henonneg : ∀ y ∈ C, 0 ≤ e y)
    (μ : ℕ → Measure α) [∀ n, IsProbabilityMeasure (μ n)] (t : ℕ → α → E)
    (hmem : ∀ n, ∀ᵐ x ∂μ n, t n x ∈ C)
    (hfi : ∀ n, Integrable (fun x => f (t n x)) (μ n))
    (hei : ∀ n, Integrable (fun x => e (t n x)) (μ n))
    (hfmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, f (t n x) ∂μ n) ≤ ε)
    (hemean : Tendsto (fun n => ∫ x, e (t n x) ∂μ n) atTop (𝓝 0)) :
    ∃ y ∈ C, f y ≤ 0 ∧ e y = 0 := by
  apply exists_compact_limit hC hf he
  intro ε hε
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hevent : ∀ᶠ n in atTop,
      (∫ x, e (t n x) ∂μ n) ≤ δ ^ 2 / (2 * (M + 1)) := by
    have hpos : 0 < δ ^ 2 / (2 * (M + 1)) := by positivity
    exact ((tendsto_order.mp hemean).2 (δ ^ 2 / (2 * (M + 1))) hpos).mono
      (fun n hn => hn.le)
  obtain ⟨n, hfn, hen⟩ := ((hfmean _ (half_pos hδ)).and hevent).exists
  have hgood : ∀ᵐ x ∂μ n, t n x ∈ C ∧ -M ≤ f (t n x) ∧ 0 ≤ e (t n x) := by
    filter_upwards [hmem n] with x hx
    exact ⟨hx, hfbound _ hx, henonneg _ hx⟩
  obtain ⟨x, hx, hfx, hex⟩ := exists_good_sample (μ n) hM hδ hδ1
    (hfi n) (hei n) hgood hfn hen
  exact ⟨t n x, hx, hfx.trans hδε, by rw [abs_of_nonneg (henonneg _ hx)]; exact hex.trans hδε⟩

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
