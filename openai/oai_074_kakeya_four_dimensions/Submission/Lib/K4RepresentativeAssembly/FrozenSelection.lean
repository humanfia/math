import Mathlib

/-!
Adapted from: here:o114 (session x0383).

Fixing the common anchor and source time in each world/block preserves the
averaged successful mass. The resulting law is an unnormalized restriction of
the original incidence prior.
-/

namespace Submission.Lib.K4RepresentativeAssembly

open MeasureTheory Set
open scoped ENNReal

/-- Choose one admissible source parameter in every world/block, with successful
mass at least its original average. No positive floor on an individual block is
needed. -/
theorem exists_frozen_parameters {ι : Type*} {Θ : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)]
    (π : (i : ι) → Measure (Θ i))
    (hπ : ∀ i, IsProbabilityMeasure (π i))
    (mass : (i : ι) → Θ i → ℝ≥0∞)
    (hmass : ∀ i θ, mass i θ ≤ 1)
    (U : (i : ι) → Set (Θ i)) (hU : ∀ i, π i (U i)ᶜ = 0) :
    ∃ θ : (i : ι) → Θ i, (∀ i, θ i ∈ U i) ∧
      ∀ i, (∫⁻ t, mass i t ∂π i) ≤ mass i (θ i) := by
  classical
  have hex (i : ι) : ∃ θ ∈ U i, (∫⁻ t, mass i t ∂π i) ≤ mass i θ := by
    haveI := hπ i
    have hb : (∫⁻ t, mass i t ∂π i) ≤ 1 := by
      calc
        _ ≤ ∫⁻ _t, (1 : ℝ≥0∞) ∂π i := lintegral_mono (hmass i)
        _ = 1 := by simp
    obtain ⟨θ, hθ, ht⟩ := exists_notMem_null_lintegral_le
      (ne_of_lt (hb.trans_lt (by simp))) (hU i)
    exact ⟨θ, by simpa using hθ, ht⟩
  choose θ hθ hm using hex
  exact ⟨θ, hθ, hm⟩

/-- Freezing separately in each block preserves the globally weighted mass. -/
theorem exists_frozen_weighted_mass {ι : Type*} [Fintype ι] {Θ : ι → Type*}
    [∀ i, MeasurableSpace (Θ i)]
    (π : (i : ι) → Measure (Θ i))
    (hπ : ∀ i, IsProbabilityMeasure (π i))
    (mass : (i : ι) → Θ i → ℝ≥0∞)
    (hmass : ∀ i θ, mass i θ ≤ 1)
    (U : (i : ι) → Set (Θ i)) (hU : ∀ i, π i (U i)ᶜ = 0)
    (w : ι → ℝ≥0∞) :
    ∃ θ : (i : ι) → Θ i, (∀ i, θ i ∈ U i) ∧
      (∑ i, w i * ∫⁻ t, mass i t ∂π i) ≤ ∑ i, w i * mass i (θ i) := by
  obtain ⟨θ, hθ, hm⟩ := exists_frozen_parameters π hπ mass hmass U hU
  refine ⟨θ, hθ, Finset.sum_le_sum fun i _ => ?_⟩
  gcongr
  exact hm i

/-- A successful section has at least the average mass and remains a measurable
restriction of the original product prior. -/
theorem exists_frozen_section {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (π : Measure Θ) (μ : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {S : Set (Θ × X)} (hS : MeasurableSet S)
    {U : Set Θ} (hU : π Uᶜ = 0) :
    ∃ θ ∈ U, MeasurableSet (Prod.mk θ ⁻¹' S) ∧
      (π.prod μ) S ≤ μ (Prod.mk θ ⁻¹' S) ∧
      μ.restrict (Prod.mk θ ⁻¹' S) ≤ μ := by
  have hb : (∫⁻ θ, μ (Prod.mk θ ⁻¹' S) ∂π) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _θ, (1 : ℝ≥0∞) ∂π := lintegral_mono fun _ => prob_le_one
      _ = 1 := by simp
  obtain ⟨θ, hθ, ht⟩ := exists_notMem_null_lintegral_le
    (ne_of_lt (hb.trans_lt (by simp))) hU
  refine ⟨θ, by simpa using hθ,
    hS.preimage (measurable_const.prodMk measurable_id), ?_, Measure.restrict_le_self⟩
  simpa only [Measure.prod_apply hS] using ht

end Submission.Lib.K4RepresentativeAssembly
