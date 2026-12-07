import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalPolyhedron

open Set
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Closed polygon disks may touch along their rims. Their interiors are
either disjoint or one disk contains the other. -/
def NestedOrDisjoint (J K : PolygonalCircle) : Prop :=
  J.closedRegion ⊆ K.closedRegion ∨ K.closedRegion ⊆ J.closedRegion ∨
    Disjoint J.interiorRegion K.interiorRegion

theorem NestedOrDisjoint.symm {J K : PolygonalCircle} (h : NestedOrDisjoint J K) :
    NestedOrDisjoint K J := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem polygon_separates (J : PolygonalCircle) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hc : IsPreconnected K) (hd : Disjoint K J.carrier) :
    K ⊆ J.interiorRegion ∨ K ⊆ J.exteriorRegion := by
  apply hc.subset_or_subset J.isOpen_interiorRegion J.isOpen_exteriorRegion J.disjoint_interior_exterior
  rw [J.interior_union_exterior]
  exact hd.subset_compl_right

/-- A connected polygon lying on one closed side of a second polygon
has compatible disks, even if the two polygonal curves have common edges. -/
theorem nested_or_disjoint_of_one_side (J K : PolygonalCircle)
    (side : J.carrier ⊆ K.closedRegion ∨ Disjoint J.carrier K.interiorRegion) :
    NestedOrDisjoint J K := by
  rcases side with hin|hout
  · have h := polygon_separates J K.isConnected_exteriorRegion.isPreconnected
      (K.disjoint_closedRegion_exteriorRegion.symm.mono_right hin)
    have out := h.resolve_left (fun hi => K.not_isBounded_exteriorRegion (J.isBounded_interiorRegion.subset hi))
    left
    intro z hz
    by_contra hn
    have hv : z ∉ K.carrier := fun h => hn (K.closedRegion_eq_union.symm.subset (Or.inr h))
    have mem : z ∈ K.interiorRegion ∪ K.exteriorRegion := K.interior_union_exterior.symm ▸ hv
    exact disjoint_left.mp J.disjoint_closedRegion_exteriorRegion hz
      (out (mem.resolve_left fun h => hn (subset_closure h)))
  · rcases polygon_separates J K.isConnected_interiorRegion.isPreconnected hout.symm with hi|he
    · exact Or.inr (Or.inl (closure_mono hi))
    · exact Or.inr (Or.inr (J.disjoint_interior_exterior.mono_right he))

/-- A minimal disk has no other rim in its open interior. The minimality is
only used for the containment in the reverse direction. -/
theorem NestedOrDisjoint.minimal_interior {J K : PolygonalCircle} (h : NestedOrDisjoint J K)
    (hmin : K.closedRegion ⊆ J.closedRegion → J.closedRegion ⊆ K.closedRegion) :
    Disjoint J.interiorRegion K.carrier := by
  have inside (ss : J.closedRegion ⊆ K.closedRegion) : Disjoint J.interiorRegion K.carrier := by
    have hi := interior_mono ss
    rw [J.interior_closedRegion,K.interior_closedRegion] at hi
    exact disjoint_left.mpr fun x hx hk =>
      (show x ∈ K.carrierᶜ from K.interior_union_exterior ▸ Or.inl (hi hx)) hk
  rcases h with h|h|h
  · exact inside h
  · exact inside (hmin h)
  · exact (h.closure_right J.isOpen_interiorRegion).mono_right (show K.carrier ⊆ K.closedRegion from K.closedRegion_eq_union ▸ subset_union_right)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
