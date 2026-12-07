-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/InnermostPolygon.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalPolyhedron
import ChallengeDeps

/-! Innermost disks for horizontal cuts of a polyhedral surface. -/

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise
open LeanEval.Topology.ClassificationOfSurfaces

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Slicing

private theorem outside_disk (J : PolygonalCircle) : J.exteriorRegion = J.closedRegionᶜ := by
  apply Subset.antisymm
  · exact J.disjoint_closedRegion_exteriorRegion.symm.subset_compl_right
  · intro z hz
    rw [J.closedRegion_eq_union] at hz
    have hc : z ∈ J.carrierᶜ := fun h => hz (Or.inr h)
    exact ((J.interior_union_exterior.symm ▸ hc : z ∈ J.interiorRegion ∪ J.exteriorRegion)).resolve_left
      (fun h => hz (Or.inl h))

/-- A polygon strictly inside another carries its whole closed disk with it. -/
theorem nested_disk {J K : PolygonalCircle} (h : K.carrier ⊆ J.interiorRegion) :
    K.closedRegion ⊆ J.interiorRegion := by
  have hout : closure J.exteriorRegion = J.interiorRegionᶜ := by
    rw [outside_disk, closure_compl, J.interior_closedRegion]
  have hc : IsPreconnected J.interiorRegionᶜ := hout ▸ J.isConnected_exteriorRegion.isPreconnected.closure
  have havoid : J.interiorRegionᶜ ⊆ K.interiorRegion ∪ K.exteriorRegion := by
    rw [K.interior_union_exterior]
    exact compl_subset_compl.mpr h
  have hs := hc.subset_or_subset K.isOpen_interiorRegion K.isOpen_exteriorRegion
    K.disjoint_interior_exterior havoid
  have he := hs.resolve_left (fun hi => J.not_isBounded_exteriorRegion <|
    K.isBounded_interiorRegion.subset (J.disjoint_interior_exterior.symm.subset_compl_right.trans hi))
  rw [outside_disk] at he
  exact compl_subset_compl.mp he

/-- Among a nonempty finite disjoint family of polygonal circles, one closed disk avoids
every other circle. In particular its interior misses the full union. -/
theorem innermost_polygon {ι : Type*} [Finite ι] [Nonempty ι] (C : ι → PolygonalCircle)
    (hd : Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier)) :
    ∃ i, (∀ j, j ≠ i → Disjoint (C i).closedRegion (C j).carrier) ∧
      Disjoint (C i).interiorRegion (⋃ j, (C j).carrier) := by
  classical
  obtain ⟨i, _, hmin⟩ := (finite_univ : (univ : Set ι).Finite).exists_minimalFor
    (fun i => (C i).closedRegion) univ univ_nonempty
  have hsep (j : ι) (hji : j ≠ i) : Disjoint (C i).closedRegion (C j).carrier := by
    have hsub : (C j).carrier ⊆ (C i).interiorRegion ∪ (C i).exteriorRegion := by
      rw [(C i).interior_union_exterior]
      exact (hd hji).subset_compl_right
    rcases (C j).isConnected_carrier.isPreconnected.subset_or_subset (C i).isOpen_interiorRegion
      (C i).isOpen_exteriorRegion (C i).disjoint_interior_exterior hsub with h | h
    · have hn := nested_disk h
      have hh := hmin (show j ∈ univ from trivial) (hn.trans (subset_closure : (C i).interiorRegion ⊆ _))
      obtain ⟨z, hz⟩ := (C i).carrier_nonempty
      have hzc : z ∈ (C i).closedRegion := (C i).closedRegion_eq_union ▸ Or.inr hz
      have hzi := hn (hh hzc)
      exact False.elim <| (show z ∈ (C i).carrierᶜ from
        (C i).interior_union_exterior ▸ Or.inl hzi) hz
    · exact (C i).disjoint_closedRegion_exteriorRegion.mono_right h
  refine ⟨i, hsep, disjoint_iUnion_right.mpr fun j => ?_⟩
  by_cases he : j = i
  · subst j
    exact Set.disjoint_left.mpr fun z hz hc =>
      (show z ∈ (C i).carrierᶜ from (C i).interior_union_exterior ▸ Or.inl hz) hc
  · exact (hsep j he).mono_left subset_closure

/-- The open disk selected in a plane section lies entirely on one side of the surface. -/
theorem innermost_slice_disk {ι : Type*} [Finite ι] [Nonempty ι] (C : ι → PolygonalCircle)
    (hd : Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier))
    (p : EuclideanSpace ℝ (Fin 2) → R3) (hp : Continuous p) (D : Set R3)
    (hsec : p ⁻¹' frontier D = ⋃ i, (C i).carrier) :
    ∃ i, (∀ j, j ≠ i → Disjoint (C i).closedRegion (C j).carrier) ∧
      (MapsTo p (C i).interiorRegion (interior D) ∨
        MapsTo p (C i).interiorRegion (interior Dᶜ)) := by
  obtain ⟨i, hi, hdis⟩ := innermost_polygon C hd
  refine ⟨i, hi, ?_⟩
  have hsub : p '' (C i).interiorRegion ⊆ (frontier D)ᶜ := by
    rintro _ ⟨z,hz,rfl⟩ h
    exact disjoint_left.mp hdis hz (hsec ▸ (show z ∈ p ⁻¹' frontier D from h))
  have hparts : (frontier D)ᶜ = interior D ∪ interior Dᶜ := by
    rw [frontier, Set.compl_sdiff, interior_compl]
  rw [hparts] at hsub
  simpa only [mapsTo_iff_image_subset] using
    ((C i).isConnected_interiorRegion.isPreconnected.image p hp.continuousOn).subset_or_subset
      isOpen_interior isOpen_interior (disjoint_compl_right.mono interior_subset interior_subset) hsub

end Slicing
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
