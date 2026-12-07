import Submission.Obl.hs304_simply_connected_cw_comparison.CellPresentation
import Submission.Obl.hs304_cw_compact_finite_subcomplex.Compact

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Metric Set Topology

namespace Submission.Obl.hs304_simply_connected_cw_comparison.CellPresentation

/-- Compact support, expressed directly in characteristic-map data. -/
theorem Data.exists_finite_characteristic_cover {X : Type} [TopologicalSpace X] [T2Space X]
    (P : Data X) {K : Set X} (hK : IsCompact K) :
    ∃ I : Π m, Finset (P.cell m), K ⊆ ⋃ m, ⋃ c ∈ I m, range (P.characteristic m c) := by
  classical
  letI : CWComplex (univ : Set X) := P.toCWComplex
  let J : Set (Σ m, P.cell m) :=
    {s | (K ∩ CWComplex.openCell (C := (univ : Set X)) s.1 s.2).Nonempty}
  have hJ : J.Finite :=
    Submission.Obl.hs304_cw_compact_finite_subcomplex.finite_cells_meeting_compact
      univ hK (subset_univ K)
  have hinj (m : ℕ) : Function.Injective (fun c : P.cell m ↦ (⟨m, c⟩ : Σ m, P.cell m)) := by
    intro a b hab
    exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2
  let I (m : ℕ) : Finset (P.cell m) :=
    (Set.Finite.preimage_embedding ⟨fun c ↦ ⟨m, c⟩, hinj m⟩ hJ).toFinset
  refine ⟨I, ?_⟩
  intro x hx
  have hxall : x ∈ ⋃ m, ⋃ c : RelCWComplex.cell (univ : Set X) m,
      CWComplex.openCell m c := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ x
  obtain ⟨m, c, hxc⟩ := mem_iUnion₂.mp hxall
  have hc : c ∈ I m := by
    change c ∈ (Set.Finite.preimage_embedding _ hJ).toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, hx, hxc⟩
  have hxclosed := CWComplex.openCell_subset_closedCell m c hxc
  change x ∈ P.toDiskCellPresentation.extended m c '' closedBall 0 1 at hxclosed
  rw [P.toDiskCellPresentation.extended_image_closedBall] at hxclosed
  simp only [mem_iUnion, exists_prop]
  exact ⟨m, c, hc, hxclosed⟩

end Submission.Obl.hs304_simply_connected_cw_comparison.CellPresentation
