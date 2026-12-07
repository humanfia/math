import Mathlib

namespace Submission.Obl.k4_horizontal_endpoint_wide_return

open MeasureTheory Set

/-- Prune all light entries against fixed reference weights at once. The floors
are measured under the final restriction, including after other layers were pruned. -/
theorem simultaneous_reference_floors {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (w : ι → ENNReal) (μ : Measure Ω) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ Gᶜ ≤ ∑ i ∈ s, w i ∧
      ∀ i ∈ s, (μ.restrict G) (E i) = 0 ∨ w i ≤ (μ.restrict G) (E i) := by
  classical
  revert μ
  refine Finset.strongInductionOn s ?_
  intro s ih μ
  by_cases hall : ∀ i ∈ s, w i ≤ μ (E i)
  · refine ⟨univ, MeasurableSet.univ, by simp, ?_⟩
    intro i hi
    exact Or.inr (by simpa using hall i hi)
  · push Not at hall
    obtain ⟨i, hi, hlight⟩ := hall
    obtain ⟨G, hG, hloss, hgood⟩ :=
      ih (s.erase i) (Finset.erase_ssubset hi) (μ.restrict (E i)ᶜ)
    refine ⟨G ∩ (E i)ᶜ, hG.inter (hE i).compl, ?_, ?_⟩
    · have hcover : (G ∩ (E i)ᶜ)ᶜ ⊆ E i ∪ (Gᶜ ∩ (E i)ᶜ) := by
        intro p hp
        by_cases hpi : p ∈ E i
        · exact Or.inl hpi
        · exact Or.inr ⟨fun hpG => hp ⟨hpG, hpi⟩, hpi⟩
      calc
        μ (G ∩ (E i)ᶜ)ᶜ ≤ μ (E i ∪ (Gᶜ ∩ (E i)ᶜ)) := measure_mono hcover
        _ ≤ μ (E i) + μ (Gᶜ ∩ (E i)ᶜ) := measure_union_le _ _
        _ = μ (E i) + (μ.restrict (E i)ᶜ) Gᶜ := by
          rw [Measure.restrict_apply hG.compl]
        _ ≤ w i + ∑ j ∈ s.erase i, w j := add_le_add hlight.le hloss
        _ = ∑ j ∈ s, w j := Finset.add_sum_erase _ _ hi
    · intro j hj
      by_cases hji : j = i
      · subst j
        left
        rw [Measure.restrict_apply (hE i)]
        have hempty : E i ∩ (G ∩ (E i)ᶜ) = ∅ := by
          ext p; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false]; tauto
        rw [hempty, measure_empty]
      · have hgoodj := hgood j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        rw [Measure.restrict_restrict hG] at hgoodj
        exact hgoodj

/-- The simultaneous pruning is a restriction of the original law and charges
its entire deletion to the sum of the old reference weights. -/
theorem exists_simultaneous_floor_measure {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (w : ι → ENNReal) (μ : Measure Ω) :
    ∃ ρ : Measure Ω, ρ ≤ μ ∧ μ univ ≤ ρ univ + ∑ i ∈ s, w i ∧
      ∀ i ∈ s, ρ (E i) = 0 ∨ w i ≤ ρ (E i) := by
  obtain ⟨G, hG, hloss, hgood⟩ := simultaneous_reference_floors s E hE w μ
  refine ⟨μ.restrict G, Measure.restrict_le_self, ?_, hgood⟩
  rw [Measure.restrict_apply_univ]
  calc
    μ univ = μ G + μ Gᶜ := (measure_add_measure_compl hG).symm
    _ ≤ μ G + ∑ i ∈ s, w i := add_le_add le_rfl hloss

/-- If an original finite layer covers the law, the surviving heavy entries
still cover the final law. This works with several layers by using disjoint index types. -/
theorem simultaneous_floor_support {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (w : ι → ENNReal) (μ : Measure Ω)
    (hcover : ∀ᵐ p ∂μ, ∃ i ∈ s, p ∈ E i) :
    ∃ (ρ : Measure Ω) (S : Finset ι),
      ρ ≤ μ ∧ μ univ ≤ ρ univ + ∑ i ∈ s, w i ∧ S ⊆ s ∧
      (∀ i ∈ S, w i ≤ ρ (E i)) ∧ (∀ᵐ p ∂ρ, ∃ i ∈ S, p ∈ E i) := by
  classical
  obtain ⟨ρ, hρ, hloss, hgood⟩ := exists_simultaneous_floor_measure s E hE w μ
  let S := s.filter (fun i => w i ≤ ρ (E i))
  refine ⟨ρ, S, hρ, hloss, Finset.filter_subset _ _, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · have htrace : ∀ᵐ p ∂ρ, ∀ i : s, p ∈ E i → w i ≤ ρ (E i) := by
      apply ae_all_iff.mpr
      intro i
      rcases hgood i i.property with hz | hh
      · have hnot : ∀ᵐ p ∂ρ, p ∉ E i := by
          rw [ae_iff]
          simpa only [not_not, Set.ofPred_mem_eq] using hz
        filter_upwards [hnot] with p hp
        exact fun hmem => (hp hmem).elim
      · exact Filter.Eventually.of_forall (fun p _ => hh)
    filter_upwards [hcover.filter_mono (ae_mono hρ), htrace] with p hp htrace
    obtain ⟨i, hi, hpi⟩ := hp
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, htrace ⟨i, hi⟩ hpi⟩, hpi⟩

end Submission.Obl.k4_horizontal_endpoint_wide_return
