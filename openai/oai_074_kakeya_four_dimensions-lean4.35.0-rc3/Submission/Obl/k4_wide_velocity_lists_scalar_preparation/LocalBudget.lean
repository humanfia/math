import Mathlib

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Full original deep-label weights, localized inside one original parent,
are charged to that parent's full time-times-prior reference. -/
theorem localized_original_weight_budget
    {α ι : Type*} [MeasurableSpace α]
    (ν : Measure α) (S : Finset ι) (A : ι → Set α) (t q : ι → ℝ)
    (A₀ : Set α) (t₀ q₀ : ℝ)
    (hA : ∀ i ∈ S, MeasurableSet (A i))
    (hdisj : Set.PairwiseDisjoint (↑S) (fun i => A i ×ˢ Ico (t i) (t i + q i)))
    (hsubA : ∀ i ∈ S, A i ⊆ A₀)
    (hsubT : ∀ i ∈ S, Ico (t i) (t i + q i) ⊆ Ico t₀ (t₀ + q₀)) :
    (∑ i ∈ S, ENNReal.ofReal (q i) * ν (A i)) ≤ ENNReal.ofReal q₀ * ν A₀ := by
  have hterm (i : ι) :
      (ν.prod volume) (A i ×ˢ Ico (t i) (t i + q i)) = ENNReal.ofReal (q i) * ν (A i) := by
    rw [Measure.prod_prod, Real.volume_Ico, show t i + q i - t i = q i by ring, mul_comm]
  have hparent : (ν.prod volume) (A₀ ×ˢ Ico t₀ (t₀ + q₀)) =
      ENNReal.ofReal q₀ * ν A₀ := by
    rw [Measure.prod_prod, Real.volume_Ico, show t₀ + q₀ - t₀ = q₀ by ring, mul_comm]
  calc
    _ = ∑ i ∈ S, (ν.prod volume) (A i ×ˢ Ico (t i) (t i + q i)) := by
      simp only [hterm]
    _ = (ν.prod volume) (⋃ i ∈ S, A i ×ˢ Ico (t i) (t i + q i)) :=
      (measure_biUnion_finset hdisj (fun i hi => (hA i hi).prod measurableSet_Ico)).symm
    _ ≤ (ν.prod volume) (A₀ ×ˢ Ico t₀ (t₀ + q₀)) := by
      apply measure_mono
      intro p hp
      obtain ⟨i, hiS, hpi⟩ := mem_iUnion₂.mp hp
      exact ⟨hsubA i hiS hpi.1, hsubT i hiS hpi.2⟩
    _ = _ := hparent

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
