-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/WeightedTrimming.lean
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.ModelBounds

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover

open Set MeasureTheory Filter

/-- Overlapping finite candidates may be charged once each to their own
original reference weights. No disjointness or conditioned law is needed. -/
theorem weighted_heavy_cover {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (U : ι → Set Ω) (hU : ∀ i, MeasurableSet (U i))
    (w : ι → ENNReal) (τ δ : ENNReal) (hcover : μ (⋃ i, U i)ᶜ ≤ δ) :
    ∃ E : ι → Set Ω,
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, E i ⊆ U i) ∧
      (∀ i, (E i).Nonempty → τ * w i ≤ μ (U i)) ∧
      μ (⋃ i, E i)ᶜ ≤ δ + τ * ∑ i, w i := by
  classical
  let E : ι → Set Ω := fun i => if τ * w i ≤ μ (U i) then U i else ∅
  let D : ι → Set Ω := fun i => if τ * w i ≤ μ (U i) then ∅ else U i
  have hD (i : ι) : μ (D i) ≤ τ * w i := by
    dsimp [D]
    split_ifs with hi
    · simp
    · exact (lt_of_not_ge hi).le
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [E]
    split_ifs
    · exact hU i
    · exact MeasurableSet.empty
  · intro i
    dsimp [E]
    split_ifs <;> simp
  · intro i hi
    by_contra h
    simp [E, h] at hi
  · have hsub : (⋃ i, E i)ᶜ ⊆ (⋃ i, U i)ᶜ ∪ ⋃ i, D i := by
      intro u hu
      by_cases hmem : u ∈ ⋃ i, U i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
        have hlight : ¬ τ * w i ≤ μ (U i) := by
          intro h
          exact hu (mem_iUnion.mpr ⟨i, by simpa [E, h] using hi⟩)
        exact Or.inr (mem_iUnion.mpr ⟨i, by simpa [D, hlight] using hi⟩)
      · exact Or.inl hmem
    calc
      _ ≤ μ ((⋃ i, U i)ᶜ ∪ ⋃ i, D i) := measure_mono hsub
      _ ≤ μ (⋃ i, U i)ᶜ + μ (⋃ i, D i) := measure_union_le _ _
      _ ≤ δ + ∑ i, μ (D i) := add_le_add hcover (measure_iUnion_fintype_le _ _)
      _ ≤ δ + ∑ i, τ * w i := add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hD i))
      _ = δ + τ * ∑ i, w i := by rw [Finset.mul_sum]

namespace Model

variable {α : Type*} [MeasurableSpace α] (p : Model α)

/-- Summing original true-label reference weights over a finite coarse
palette costs just the palette size. -/
theorem palette_assignment_budget (hp : p.Valid) {k : ℕ} {s : ℝ}
    (hA : ∀ i, MeasurableSet (p.A k s i))
    (hdisj : ∀ i i', i ≠ i' → p.j k s i = p.j k s i' →
      Disjoint (p.A k s i) (p.A k s i')) (M : ℕ) :
    (∑ z : Fin M × Fin (p.n k s),
      ENNReal.ofReal (p.q k s) * p.ν k (p.A k s z.2)) ≤ (M : ENNReal) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _u : Fin M, (1 : ENNReal) :=
      Finset.sum_le_sum (fun _ _ => original_assignment_budget p k s (hp.basic k).2.1 hA hdisj)
    _ = _ := by simp

end Model

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover
