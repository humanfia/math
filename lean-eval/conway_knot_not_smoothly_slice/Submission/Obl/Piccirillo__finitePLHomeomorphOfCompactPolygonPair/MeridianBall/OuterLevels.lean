-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/OuterLevels.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Exterior
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.PlanarLevels

open Set Function Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Keep only the maximal disks of a finite family of disjoint Jordan rims. -/
theorem maximal_polygon_disks (F : Finset PolygonalCircle)
    (pairs : ∀ J ∈ F, ∀ K ∈ F, J ≠ K → Disjoint J.carrier K.carrier) :
    ∃ M ⊆ F, (∀ J ∈ F, ∃ K ∈ M, J.closedRegion ⊆ K.closedRegion) ∧
      Pairwise fun (i j : M) => Disjoint i.val.closedRegion j.val.closedRegion := by
  classical
  let family := PolygonalCircle.closedRegion '' (F : Set PolygonalCircle)
  let M := F.filter fun J => Maximal (· ∈ family) J.closedRegion
  have mem (J) : J ∈ M ↔ J ∈ F ∧ Maximal (· ∈ family) J.closedRegion := Finset.mem_filter
  refine ⟨M,Finset.filter_subset ..,?_,?_⟩
  · intro J hJ
    obtain ⟨S,le,hm⟩ := (F.finite_toSet.image PolygonalCircle.closedRegion).exists_le_maximal
      (mem_image_of_mem PolygonalCircle.closedRegion hJ)
    obtain ⟨K,hK,rfl⟩ := hm.1
    exact ⟨K,(mem K).mpr ⟨hK,hm⟩,le⟩
  · intro i j hij
    have mi := (mem _).mp i.2
    have mj := (mem _).mp j.2
    have hc := pairs _ mi.1 _ mj.1 (fun eq => hij (Subtype.ext eq))
    have no {J K : PolygonalCircle} (mJ : Maximal (· ∈ family) J.closedRegion)
        (inK : K.closedRegion ∈ family) (sub : J.closedRegion ⊆ K.interiorRegion) : False := by
      have rev : K.closedRegion ⊆ J.closedRegion := mJ.2 inK (sub.trans (K.closedRegion_eq_union ▸ subset_union_left))
      obtain ⟨x,hx⟩ := K.carrier_nonempty
      have inn := sub (rev (K.closedRegion_eq_union.symm.subset (Or.inr hx)))
      exact (show x ∈ K.carrierᶜ from K.interior_union_exterior ▸ Or.inl inn) hx
    apply disjoint_left.mpr
    intro x hx hy
    exact (closed_regions_at_common_point hc hx hy).elim (no mi.2 mj.2.1) (no mj.2 mi.2.1)

/-- Outside finitely many disjoint closed disks, a regular height below the
top plateau is strictly below its chosen value. The disk interiors contain
every point higher than that value, and every selected rim has exactly that value. -/
theorem outer_level_disks (p : AffineBasis (Fin 3) ℝ Plane) (f : Plane → ℝ)
    (cf : Continuous f) (ff : Formulas f) (bound : ∀ x, f x ≤ 1)
    (outside : ∀ x ∉ interior (triangle p), f x = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ M : Finset PolygonalCircle,
      (∀ J ∈ M, J.closedRegion ⊆ interior (triangle p)) ∧
      (∀ J ∈ M, ∀ x ∈ J.carrier, f x = t) ∧
      (Pairwise fun (i j : M) => Disjoint i.val.closedRegion j.val.closedRegion) ∧
      ∀ x, (∀ J ∈ M, x ∉ J.closedRegion) → f x < t := by
  classical
  obtain ⟨t,ht,F,pairs,level⟩ := regular_planar_levels p f cf ff bound outside ha hab
  obtain ⟨M,sub,cover,dis⟩ := maximal_polygon_disks F pairs
  have tp := ha.trans_lt ht.1
  have eqr (J : PolygonalCircle) (hJ : J ∈ F) {x} (hx : x ∈ J.carrier) : f x = t :=
    (level x).2 ⟨J,hJ,hx⟩
  have ins (J : PolygonalCircle) (hJ : J ∈ F) : J.closedRegion ⊆ interior (triangle p) := by
    apply compact_subset_convex_of_frontier J.isCompact_closedRegion (convex_convexHull ℝ _).interior
    rw [J.frontier_closedRegion]
    exact fun x hx => by_contra fun hn => tp.ne ((outside x hn).symm.trans (eqr J hJ hx))
  let X := (⋃ i : M, i.val.closedRegion)ᶜ
  have extP : IsPreconnected X := exterior_polygon_family (fun i : M => i.val) dis
  have miss {x : Plane} (hx : x ∈ X) : f x ≠ t := by
    intro he
    obtain ⟨J,hJ,hxJ⟩ := (level x).1 he
    obtain ⟨K,hK,hJK⟩ := cover J hJ
    exact hx (mem_iUnion.mpr ⟨⟨K,hK⟩,hJK (J.closedRegion_eq_union ▸ Or.inr hxJ)⟩)
  have hi : f '' X ⊆ Iio t ∪ Ioi t := by rintro _ ⟨x,hx,rfl⟩; exact (miss hx).lt_or_gt
  have side := (extP.image f cf.continuousOn).subset_or_subset isOpen_Iio isOpen_Ioi
    (disjoint_left.mpr fun _ hx hy => (show _ < t from hx).not_gt hy) hi
  have centerOut : p 0 ∉ interior (triangle p) := by
    change p 0 ∉ interior (convexHull ℝ (range p))
    rw [p.interior_convexHull]
    exact fun h => (by simpa using h (1 : Fin 3) : False)
  have base : p 0 ∈ X := by
    rintro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact centerOut (ins i.val (sub i.2) hi)
  have low := side.resolve_right (fun s =>
    tp.not_gt (outside _ centerOut ▸ s (mem_image_of_mem f base) : t < 0))
  refine ⟨t,ht,M,fun J hJ => ins J (sub hJ),fun J hJ _ hx => eqr J (sub hJ) hx,dis,fun x hx => ?_⟩
  apply low (mem_image_of_mem f (show x ∈ X from ?_))
  rintro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact hx i.val i.2 hi

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
