-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SectionFamilies.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SectionCount

/-! Comparing polygon presentations and counting the circles retained by a cut. -/

open Set LeanEval.KnotTheory Function
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem PolygonSection.component_of_connected {ι : Type*} [Finite ι] {S Z : Set SlicePlane}
    {C : ι → PolygonalCircle} (h : PolygonSection S C) (hz : IsConnected Z) (hs : Z ⊆ S) :
    ∃ i, Z ⊆ (C i).carrier := by
  classical
  obtain ⟨x,hx⟩ := hz.nonempty
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (h.cover ▸ hs hx)
  let I : Set ι := {j | j ≠ i}
  let V := ⋃ j ∈ I, (C j).carrier
  have hV : IsClosed V := (Set.toFinite I).isClosed_biUnion (fun j _ => (C j).isClosed_carrier)
  have hd : Disjoint (C i).carrier V := by
    apply disjoint_left.mpr
    intro y hy hv
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hv
    exact disjoint_left.mp (h.disjoint (Ne.symm hj)) hy hj'
  have hZ : Z ⊆ (C i).carrier ∪ V := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h.cover ▸ hs hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,he,hj⟩)
  have hempty : Z ∩ ((C i).carrier ∩ V) = ∅ := by rw [hd.inter_eq,inter_empty]
  have hh := isPreconnected_iff_subset_of_disjoint_closed.mp hz.isPreconnected
    _ _ (C i).isClosed_carrier hV hZ hempty
  exact ⟨i,hh.resolve_right (fun hv => disjoint_left.mp hd hxi (hv hx))⟩

private theorem same_index {ι : Type*} {S : Set SlicePlane} {C : ι → PolygonalCircle}
    (h : PolygonSection S C) {i j : ι} (hi : (C i).carrier ⊆ (C j).carrier) : i = j := by
  by_contra hn
  obtain ⟨z,hz⟩ := (C i).carrier_nonempty
  exact disjoint_left.mp (h.disjoint hn) hz (hi hz)

/-- The circle count is intrinsic to the planar section. -/
theorem PolygonSection.card_eq {ι κ : Type*} [Finite ι] [Finite κ] {S : Set SlicePlane}
    {C : ι → PolygonalCircle} {D : κ → PolygonalCircle} (hc : PolygonSection S C)
    (hd : PolygonSection S D) : Nat.card ι = Nat.card κ := by
  classical
  choose f hf using fun i => hd.component_of_connected (C i).isConnected_carrier (hc.subset i)
  choose g hg using fun j => hc.component_of_connected (D j).isConnected_carrier (hd.subset j)
  exact Nat.card_congr
    { toFun := f
      invFun := g
      left_inv := fun i => (same_index hc ((hf i).trans (hg _))).symm
      right_inv := fun j => (same_index hd ((hg j).trans (hf _))).symm }

/-- Every circle at a level missing the common rim belongs to one side. -/
theorem PolygonSection.on_side {ι : Type*} {P Q : Set R3}
    (pc : IsClosed P) (qc : IsClosed Q) (q : Frame) (t : ℝ) {C : ι → PolygonalCircle}
    (h : PolygonSection ((level q t) ⁻¹' (P ∪ Q)) C)
    (hd : Disjoint ((level q t) ⁻¹' P) ((level q t) ⁻¹' Q)) :
    PolygonSection ((level q t) ⁻¹' P)
      (fun i : {i // (C i).carrier ⊆ (level q t) ⁻¹' P} => C i.val) := by
  let V := (level q t) ⁻¹' P
  let W := (level q t) ⁻¹' Q
  have hV := pc.preimage (level q t).continuous_of_finiteDimensional
  have hW := qc.preimage (level q t).continuous_of_finiteDimensional
  refine ⟨fun i j hn => h.disjoint (Subtype.val_injective.ne hn),?_⟩
  apply Subset.antisymm _ (iUnion_subset fun i => i.2)
  intro y hy
  have hy' : y ∈ (level q t) ⁻¹' (P ∪ Q) := Or.inl hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover ▸ hy')
  have side : (C i).carrier ⊆ V ∨ (C i).carrier ⊆ W := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (C i).isConnected_carrier.isPreconnected
      V W hV hW (h.subset i)
    rw [hd.inter_eq, inter_empty]
  have hm := side.resolve_right (fun hh => disjoint_left.mp hd hy (hh hi))
  exact mem_iUnion.mpr ⟨⟨i,hm⟩,hi⟩

/-- A closed side retains strictly fewer polygons when the other side meets the level. -/
theorem PolygonSection.fewer_on_side {ι : Type} [Finite ι] {P Q : Set R3}
    (pc : IsClosed P) (qc : IsClosed Q) (q : Frame) (t : ℝ) {C : ι → PolygonalCircle}
    (h : PolygonSection ((level q t) ⁻¹' (P ∪ Q)) C)
    (hd : Disjoint ((level q t) ⁻¹' P) ((level q t) ⁻¹' Q))
    (hne : ((level q t) ⁻¹' Q).Nonempty) :
    ∃ (κ : Type) (_ : Finite κ) (F : κ → PolygonalCircle),
      Nat.card κ < Nat.card ι ∧ PolygonSection ((level q t) ⁻¹' P) F := by
  classical
  obtain ⟨z,hz⟩ := hne
  have hz' : z ∈ (level q t) ⁻¹' (P ∪ Q) := Or.inr hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h.cover ▸ hz')
  have hj' : ¬ (C j).carrier ⊆ (level q t) ⁻¹' P := fun hh => disjoint_left.mp hd (hh hj) hz
  exact ⟨_,inferInstance,_,Finite.card_subtype_lt hj',h.on_side pc qc q t hd⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
