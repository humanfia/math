import Mathlib

/-! Partition finite separated sets into sets separated at a larger scale. -/

-- Adapted from this LOT tree, o012, session x0234, cb736b3a848d,
-- Submission/Obl/br3_rw_regular_middle/SeparationPartition.lean.
namespace Submission.Obl.br3_kt_critical_incidence

/-- Bounded populations in closed balls give a coloring whose classes are separated.
The number of colors includes the center of each ball. -/
theorem metric_coloring_of_local_card {E : Type*} [PseudoMetricSpace E]
    (S : Finset E) {R : ℝ} (hR : 0 ≤ R) {D : ℕ} (hD : 0 < D)
    (hlocal : ∀ x ∈ S, (S.filter (fun y => dist y x ≤ R)).card ≤ D) :
    ∃ f : E → Fin D, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → R < dist x y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => ⟨0, hD⟩, by simp⟩
  | @insert x S hx ih =>
      have hsub : ∀ z ∈ S, (S.filter (fun y => dist y z ≤ R)).card ≤ D := by
        intro z hz
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x S))).trans
          (hlocal z (Finset.mem_insert_of_mem hz))
      obtain ⟨f, hf⟩ := ih hsub
      let B := S.filter (fun y => dist y x ≤ R)
      have hB : B.card < D := by
        have hh := hlocal x (Finset.mem_insert_self x S)
        have hxB : x ∉ B := fun h => hx (Finset.mem_filter.mp h).1
        have heq : (insert x S).filter (fun y => dist y x ≤ R) = insert x B := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert, B]
          constructor
          · rintro ⟨rfl | hy, hdist⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hdist⟩
          · rintro (rfl | ⟨hy, hdist⟩)
            · exact ⟨Or.inl rfl, by simpa using hR⟩
            · exact ⟨Or.inr hy, hdist⟩
        rw [heq, Finset.card_insert_of_notMem hxB] at hh
        omega
      have hsmall : (B.image f).card < (Finset.univ : Finset (Fin D)).card := by
        simpa using Finset.card_image_le.trans_lt hB
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      let g : E → Fin D := fun y => if y = x then c else f y
      refine ⟨g, ?_⟩
      intro y hy z hz hyz hcolor
      by_cases hyx : y = x
      · subst y
        have hzx : z ≠ x := Ne.symm hyz
        have hzf : f z = c := by simpa [g, hzx] using hcolor.symm
        have hzS : z ∈ S := (Finset.mem_insert.mp hz).resolve_left hzx
        by_contra hdist
        have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hzS, by
          simpa only [dist_comm] using le_of_not_gt hdist⟩
        exact hc (Finset.mem_image.mpr ⟨z, hzB, hzf⟩)
      · by_cases hzx : z = x
        · subst z
          have hyf : f y = c := by simpa [g, hyx] using hcolor
          have hyS : y ∈ S := (Finset.mem_insert.mp hy).resolve_left hyx
          by_contra hdist
          exact hc (Finset.mem_image.mpr
            ⟨y, Finset.mem_filter.mpr ⟨hyS, le_of_not_gt hdist⟩, hyf⟩)
        · apply hf y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hyz
          simpa [g, hyx, hzx] using hcolor


end Submission.Obl.br3_kt_critical_incidence
