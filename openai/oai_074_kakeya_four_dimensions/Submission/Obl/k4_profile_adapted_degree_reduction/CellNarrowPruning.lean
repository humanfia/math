import Mathlib

/-!
# Pruning narrow packet portions cell by cell (x1100, for the original-packet return)

A source `S` is cut into finitely many disjoint measurable cells `Z k`. In each cell at most
`κ'` packets carry source incidences, and the source part of packet `b` in cell `k` that is
"narrow" lies in a set `σ b k` (a velocity strip, or a conic neighbourhood) whose source mass is
at most `cap` times the cell's source mass. Then all narrow parts together carry at most
`κ' · cap · μ S` (`narrow_mass_le`). Removing them costs a fixed small fraction of the source
when `κ' · cap` is small, with no exact-observation disintegration.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

/-- **Narrow pruning cost.** -/
theorem narrow_mass_le {X K P : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Set X) (cells : Finset K) (Z : K → Set X) (hZ : ∀ k ∈ cells, MeasurableSet (Z k))
    (hdisj : (cells : Set K).PairwiseDisjoint Z) (hcover : S ⊆ ⋃ k ∈ cells, Z k)
    (hS : MeasurableSet S) (packets : Finset P)
    (N : P → K → Set X) (σ : P → K → Set X)
    (hN : ∀ b k, N b k ⊆ S ∩ Z k ∩ σ b k)
    (meets : K → Finset P) (hmeets : ∀ k ∈ cells, ∀ b ∈ packets, (N b k).Nonempty → b ∈ meets k)
    {κ' : ℕ} (hκ : ∀ k ∈ cells, (meets k).card ≤ κ')
    {cap : ENNReal} (hcap : ∀ k ∈ cells, ∀ b ∈ meets k, μ (S ∩ Z k ∩ σ b k) ≤ cap * μ (S ∩ Z k)) :
    μ (⋃ b ∈ packets, ⋃ k ∈ cells, N b k) ≤ (κ' : ENNReal) * cap * μ S := by
  classical
  -- every narrow part of a packet lies in some cell, and only listed packets contribute
  have hsub : (⋃ b ∈ packets, ⋃ k ∈ cells, N b k) ⊆ ⋃ k ∈ cells, ⋃ b ∈ meets k, N b k := by
    intro x hx
    obtain ⟨b, hb, k, hk, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hx
    have hm : b ∈ meets k := hmeets k hk b hb ⟨x, hxk⟩
    simp only [mem_iUnion, exists_prop]
    exact ⟨k, hk, b, hm, hxk⟩
  have hcell : ∀ k ∈ cells, μ (⋃ b ∈ meets k, N b k) ≤ (κ' : ENNReal) * cap * μ (S ∩ Z k) := by
    intro k hk
    calc μ (⋃ b ∈ meets k, N b k) ≤ ∑ b ∈ meets k, μ (N b k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ meets k, cap * μ (S ∩ Z k) := by
          apply Finset.sum_le_sum
          intro b hb
          exact (measure_mono (hN b k)).trans (hcap k hk b hb)
      _ = ((meets k).card : ENNReal) * (cap * μ (S ∩ Z k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (κ' : ENNReal) * (cap * μ (S ∩ Z k)) := by
          gcongr
          exact_mod_cast hκ k hk
      _ = (κ' : ENNReal) * cap * μ (S ∩ Z k) := by ring
  have hsplit : ∑ k ∈ cells, μ (S ∩ Z k) = μ S := by
    rw [← measure_biUnion_finset]
    · congr 1
      ext x
      simp only [mem_iUnion, mem_inter_iff, exists_prop]
      constructor
      · rintro ⟨k, _, hx, _⟩
        exact hx
      · intro hx
        obtain ⟨k, hk, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hcover hx
        exact ⟨k, hk, hx, hxk⟩
    · intro k hk k' hk' hne
      exact Disjoint.mono inter_subset_right inter_subset_right (hdisj hk hk' hne)
    · intro k hk
      exact hS.inter (hZ k hk)
  calc μ (⋃ b ∈ packets, ⋃ k ∈ cells, N b k)
      ≤ μ (⋃ k ∈ cells, ⋃ b ∈ meets k, N b k) := measure_mono hsub
    _ ≤ ∑ k ∈ cells, μ (⋃ b ∈ meets k, N b k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ cells, (κ' : ENNReal) * cap * μ (S ∩ Z k) := Finset.sum_le_sum hcell
    _ = (κ' : ENNReal) * cap * μ S := by rw [← Finset.mul_sum, hsplit]

end

end Submission.Obl.k4_profile_adapted_degree_reduction
