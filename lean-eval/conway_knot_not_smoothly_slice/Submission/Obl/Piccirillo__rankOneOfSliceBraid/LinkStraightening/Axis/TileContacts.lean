-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TileContacts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileBodies

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

namespace JordanPieces

variable {C : Set Plane} {cuts : Finset (Set Plane)} (d : Partition C cuts)

theorem Partition.rim_location {J : Set Plane} (r : J ∈ d.rims) {x : Plane} (rim : x ∈ J) :
    x ∈ C ∨ ∃ P ∈ cuts, x ∈ P := by
  by_cases orig : x ∈ C
  · exact Or.inl orig
  apply Or.inr
  by_contra! empty
  have zero : multiplicity cuts x = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr empty)
  have pos : 0 < multiplicity d.rims x := Finset.card_pos.mpr ⟨J,Finset.mem_filter.mpr ⟨r,rim⟩⟩
  simp [d.boundary,orig,zero] at pos

theorem Partition.inside_rim_disjoint {J V : Set Plane} (mem : J ∈ d.rims) (other : V ∈ d.rims) :
    Disjoint (inside J) V := by
  refine Set.disjoint_left.mpr ?_
  intro x insideJ onV
  have belongs := d.cover.subset (mem_iUnion₂.mpr ⟨J,mem,insideJ⟩)
  rcases d.rim_location other onV with xC | ⟨P,c,hit⟩
  · exact inside_subset_compl belongs.1 xC
  · exact belongs.2 (mem_iUnion₂.mpr ⟨P,c,hit⟩)

end JordanPieces

namespace SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

theorem body_on_cut (a : D.Arc) (v : (D.disks (D.host a)).rims) {x : R3} (hx : x ∈ D.trace a) :
    x ∈ D.tileBody ⟨D.host a,v⟩ ↔ D.touches a v := by
  let t := D.host a
  let T := faceChart t
  let P := D.planeArc t (D.hosted a)
  have level : T.project x ∈ P := mem_image_of_mem _ hx
  have cut : P ∈ D.cutSet t := Finset.mem_image_of_mem _ (Finset.mem_univ (D.hosted a))
  have hull := D.trace_in_face a hx
  refine ⟨fun member => ?_,fun full => D.rim_sub_body _ ((D.rim_iff ⟨t,v⟩ hull).mpr (full level))⟩
  have outside : T.project x ∉ inside v.val := fun inc =>
    ((D.disks t).cover.subset (mem_iUnion₂.mpr ⟨v.val,v.property,inc⟩)).2 (mem_iUnion₂.mpr ⟨P,cut,level⟩)
  exact (D.disks t).full_cut_of_point (D.actual_crosscut a) cut (D.all_apart t (D.hosted a))
    level v.property (((D.body_iff ⟨t,v⟩ hull).mp member).resolve_right outside)

theorem trace_on_tile (a : D.Arc) (v : (D.disks (D.host a)).rims) (touch : D.touches a v) :
    D.trace a ⊆ D.tileRim ⟨D.host a,v⟩ :=
  fun _ hx => (D.rim_iff _ (D.trace_in_face a hx)).mpr (touch (mem_image_of_mem _ hx))

theorem tile_rim_location (v : D.Tile) {x : R3} (hit : x ∈ D.tileRim v) :
    x ∈ edgeSkeleton K ∨ ∃ a : D.Arc, D.host a = v.1 ∧ x ∈ D.trace a := by
  let t := v.1
  let T := faceChart t
  have hull := D.body_in_triangle v (D.rim_sub_body v hit)
  rcases (D.disks t).rim_location v.2.property ((D.rim_iff v hull).mp hit) with orig | ⟨P,mem,xP⟩
  · obtain ⟨u,us,w,ws,_,seg⟩ := (T.on_frontier hull).mp orig
    exact Or.inl ⟨u,w,K.down_closed t.property.1
      (Finset.insert_subset_iff.mpr ⟨us,Finset.singleton_subset_iff.mpr ws⟩) (by simp),seg⟩
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨y,hy,eq⟩ := xP
    have yh := D.trace_in_face a.val hy
    rw [a.property] at yh
    exact Or.inr ⟨a.val,a.property,T.project_inj yh hull eq ▸ hy⟩

theorem same_face_collision (t : CoarseTriangle K) (v w : (D.disks t).rims) (diff : v ≠ w)
    {x : R3} (hv : x ∈ D.tileBody ⟨t,v⟩) (hw : x ∈ D.tileBody ⟨t,w⟩) : x ∈ D.tileRim ⟨t,v⟩ := by
  have hull := D.body_in_triangle ⟨t,v⟩ hv
  apply (D.rim_iff ⟨t,v⟩ hull).mpr
  apply ((D.body_iff ⟨t,v⟩ hull).mp hv).resolve_right
  intro inc
  rcases (D.body_iff ⟨t,w⟩ hull).mp hw with rim | ins
  · exact Set.disjoint_left.mp ((D.disks t).inside_rim_disjoint v.property w.property) inc rim
  · exact Set.disjoint_left.mp ((D.disks t).disjoint _ v.property _ w.property (fun eq => diff (Subtype.ext eq))) inc ins

end SurfaceCuts
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
