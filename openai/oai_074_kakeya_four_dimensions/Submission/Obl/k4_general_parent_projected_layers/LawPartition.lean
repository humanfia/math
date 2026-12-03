import Mathlib

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory
open scoped ENNReal

noncomputable section

def pullbackPartition {Ω X : Type*} (E : Set Ω) (f : Ω → X) {n : ℕ}
    (A : Fin n → Set X) (i : Fin n) : Set Ω := E ∩ f ⁻¹' A i

theorem measurable_pullbackPartition {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {E : Set Ω} (hE : MeasurableSet E) {f : Ω → X} (hf : Measurable f) {n : ℕ}
    {A : Fin n → Set X} (hA : ∀ i, MeasurableSet (A i)) :
    ∀ i, MeasurableSet (pullbackPartition E f A i) := fun i => hE.inter ((hA i).preimage hf)

theorem disjoint_pullbackPartition {Ω X : Type*} (E : Set Ω) (f : Ω → X) {n : ℕ}
    {A : Fin n → Set X} (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    ∀ i j, i ≠ j → Disjoint (pullbackPartition E f A i) (pullbackPartition E f A j) := by
  intro i j hij
  exact disjoint_left.mpr fun p hp hp' => disjoint_left.mp (hA i j hij) hp.2 hp'.2

/-- Pulling a partition of a normalized pushforward back to the original law
restores the full original set mass as an exact factor in the omission cost. -/
theorem pullbackPartition_loss_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hE0 : μ E ≠ 0)
    {f : Ω → X} (hf : Measurable f) {n : ℕ} {A : Fin n → Set X}
    (hA : ∀ i, MeasurableSet (A i)) :
    μ (E \ ⋃ i, pullbackPartition E f A i) =
      μ E * ((ProbabilityTheory.cond μ E).map f) (⋃ i, A i)ᶜ := by
  have hAc : MeasurableSet (⋃ i, A i)ᶜ := (MeasurableSet.iUnion hA).compl
  have heq : (E \ ⋃ i, pullbackPartition E f A i) = f ⁻¹' (⋃ i, A i)ᶜ ∩ E := by
    ext p
    simp only [mem_diff, mem_iUnion, pullbackPartition, mem_inter_iff, mem_preimage, mem_compl_iff]
    constructor
    · rintro ⟨hp, hnot⟩
      exact ⟨fun ⟨i, hi⟩ => hnot ⟨i, hp, hi⟩, hp⟩
    · rintro ⟨hnot, hp⟩
      exact ⟨hp, fun ⟨i, _, hi⟩ => hnot ⟨i, hi⟩⟩
  rw [Measure.map_apply hf hAc, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hAc.preimage hf), ← mul_assoc,
    ENNReal.mul_inv_cancel hE0 (measure_ne_top μ E), one_mul, heq]

theorem pullbackPartition_loss_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hE0 : μ E ≠ 0)
    {f : Ω → X} (hf : Measurable f) {n : ℕ} {A : Fin n → Set X}
    (hA : ∀ i, MeasurableSet (A i)) {delta : ℝ≥0∞}
    (hloss : ((ProbabilityTheory.cond μ E).map f) (⋃ i, A i)ᶜ ≤ delta) :
    μ (E \ ⋃ i, pullbackPartition E f A i) ≤ μ E * delta := by
  rw [pullbackPartition_loss_eq μ hE hE0 hf hA]
  exact mul_le_mul' le_rfl hloss

end

end Submission.Obl.k4_general_parent_projected_layers
