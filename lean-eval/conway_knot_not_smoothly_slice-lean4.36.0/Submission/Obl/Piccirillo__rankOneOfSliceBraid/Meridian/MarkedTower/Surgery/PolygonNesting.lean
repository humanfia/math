-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PolygonNesting.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PolygonNesting.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PolygonNesting.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TouchingPolygons

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Topology
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (nested_or_disjoint_of_one_side polygon_separates)

/-- The closed caps of disjoint marked polygonal rims either nest strictly or
are disjoint, including their boundaries. -/
theorem polygon_cap_trichotomy (J K : PolygonalCircle) (d : Disjoint J.carrier K.carrier) :
    J.closedRegion ⊆ interior K.closedRegion ∨ K.closedRegion ⊆ interior J.closedRegion ∨
      Disjoint J.closedRegion K.closedRegion := by
  have side : J.carrier ⊆ K.closedRegion ∨ Disjoint J.carrier K.interiorRegion := by
    rcases polygon_separates K J.isConnected_carrier.isPreconnected d with inside | outside
    · exact Or.inl (inside.trans subset_closure)
    · exact Or.inr (K.disjoint_interior_exterior.symm.mono_left outside)
  have strict (P Q : PolygonalCircle) (dis : Disjoint P.carrier Q.carrier) (h : P.closedRegion ⊆ Q.closedRegion) :
      P.closedRegion ⊆ interior Q.closedRegion := by
    intro x hx
    by_cases inner : x ∈ interior P.closedRegion
    · exact interior_mono h inner
    · have pr : x ∈ P.carrier := P.frontier_closedRegion ▸ ⟨subset_closure hx,inner⟩
      apply by_contra
      intro outer
      exact disjoint_left.mp dis pr (Q.frontier_closedRegion ▸ ⟨subset_closure (h hx),outer⟩)
  rcases nested_or_disjoint_of_one_side J K side with a | a | a
  · exact Or.inl (strict J K d a)
  · exact Or.inr (Or.inl (strict K J d.symm a))
  · refine Or.inr (Or.inr (disjoint_left.mpr fun x hx hy => ?_))
    have notJ : x ∉ J.interiorRegion := fun h => disjoint_left.mp (a.closure_right J.isOpen_interiorRegion) h hy
    have notK : x ∉ K.interiorRegion := fun h => disjoint_left.mp (a.closure_left K.isOpen_interiorRegion) hx h
    exact disjoint_left.mp d ((J.closedRegion_eq_union ▸ hx).resolve_left notJ)
      ((K.closedRegion_eq_union ▸ hy).resolve_left notK)

/-- A double curve contained in the open parameter disk has its whole cap
in that open disk. -/
theorem cap_in_open_disk (J D : PolygonalCircle) (inside : J.carrier ⊆ interior D.closedRegion) :
    J.closedRegion ⊆ interior D.closedRegion := by
  have dj : Disjoint J.carrier D.carrier :=
    disjoint_left.mpr fun x hx hy => (D.frontier_closedRegion.symm ▸ hy).2 (inside hx)
  rcases polygon_cap_trichotomy J D dj with h | h | h
  · exact h
  · have mem := J.vertex_mem_carrier 0
    have hi := h (interior_subset (inside mem))
    exact ((J.frontier_closedRegion.symm ▸ mem).2 hi).elim
  · have mem := J.vertex_mem_carrier 0
    exact (disjoint_left.mp h (J.isCompact_closedRegion.isClosed.frontier_subset
      (J.frontier_closedRegion.symm ▸ mem)) (interior_subset (inside mem))).elim

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
