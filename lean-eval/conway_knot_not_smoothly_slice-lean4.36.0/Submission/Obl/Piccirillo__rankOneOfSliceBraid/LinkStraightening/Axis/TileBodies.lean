-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TileBodies.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PathRegions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.JordanBoundaries

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh vertex_of_face)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

noncomputable def tileRim (a : D.Tile) : Set R3 := (faceChart a.1).place '' a.2.val
noncomputable def tileBody (a : D.Tile) : Set R3 := (faceChart a.1).place '' (a.2.val ∪ inside a.2.val)

theorem rim_sub_body (a : D.Tile) : D.tileRim a ⊆ D.tileBody a := image_mono subset_union_left

theorem body_in_triangle (a : D.Tile) : D.tileBody a ⊆ convexHull ℝ (a.1.val:Set R3) := by
  rintro _ ⟨w,hw,rfl⟩
  let T := faceChart a.1
  have sub := (D.disks a.1).body_sub a.2.property T.body_jordan.1 hw
  apply T.place_in_hull
  rcases sub with rim | cell
  · exact T.body_closed.frontier_subset rim
  · exact interior_subset (T.body_jordan.2 ▸ cell)

theorem rim_iff (a : D.Tile) {x : R3} (hx : x ∈ convexHull ℝ (a.1.val : Set R3)) :
    x ∈ D.tileRim a ↔ (faceChart a.1).project x ∈ a.2.val := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [(faceChart a.1).project_place]
  · exact fun h => ⟨_,h,(faceChart a.1).place_project hx⟩

theorem body_iff (a : D.Tile) {x : R3} (hx : x ∈ convexHull ℝ (a.1.val : Set R3)) :
    x ∈ D.tileBody a ↔ (faceChart a.1).project x ∈ a.2.val ∪ inside a.2.val := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [(faceChart a.1).project_place]
  · exact fun h => ⟨_,h,(faceChart a.1).place_project hx⟩

theorem body_at_outer_rim (a : D.Tile) {x : R3} (hx : x ∈ convexHull ℝ (a.1.val : Set R3))
    (rim : (faceChart a.1).project x ∈ frontier (faceChart a.1).body) :
    x ∈ D.tileBody a ↔ x ∈ D.tileRim a := by
  refine ⟨fun h => (D.rim_iff a hx).mpr ?_,fun h => D.rim_sub_body a h⟩
  exact ((D.body_iff a hx).mp h).resolve_right fun insideJ =>
    inside_subset_compl ((D.disks a.1).inside_sub a.2.property insideJ) rim

theorem body_at_open_seam (e : CoarseEdge K) (j : D.EdgeGap e) (p : e.Page)
    (v : (D.disks p.val).rims) {x : R3} (seam : x ∈ D.seam e j) :
    x ∈ D.tileBody ⟨p.val,v⟩ ↔ v = D.owner e j p := by
  have hull := e.hull_in_page p (D.seam_hull e j seam)
  exact (D.body_at_outer_rim ⟨p.val,v⟩ hull (e.hull_on_rim p (D.seam_hull e j seam))).trans
    ((D.rim_iff ⟨p.val,v⟩ hull).trans (D.owner_unique e j p seam v))

theorem closedSeam_on_tile (e : CoarseEdge K) (j : D.EdgeGap e) (p : e.Page) :
    D.closedSeam e j ⊆ D.tileRim (D.seamTile e j p) :=
  fun _ hx => (D.rim_iff _ (e.hull_in_page p (D.closedSeam_hull e j hx))).mpr (D.owner_closed e j p hx)

theorem vertex_on_face_rim (t : CoarseTriangle K) (x : t.val) :
    (faceChart t).project x.val ∈ frontier (faceChart t).body := by
  have high : 1 < t.val.card := by rw [t.property.2]; decide
  obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp high
  obtain ⟨y,hy,diff⟩ : ∃ y ∈ t.val, x.val ≠ y := by
    by_cases eq : x.val = p
    · exact ⟨q,hq,eq.trans_ne ne⟩
    · exact ⟨p,hp,eq⟩
  exact ((faceChart t).on_frontier (subset_convexHull ℝ _ x.property)).mpr
    ⟨x.val,x.property,y,hy,diff,left_mem_segment ..⟩

theorem vertex_avoids_planar_arc (t : CoarseTriangle K) (x : t.val) (Q : Set Plane)
    (hQ : Q ∈ D.cutSet t) : (faceChart t).project x.val ∉ Q := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hQ
  rintro ⟨y,hy,eq⟩
  have on : y ∈ convexHull ℝ (t.val:Set R3) := by
    have inc := D.trace_in_face a.val hy
    rwa [a.property] at inc
  have same := (faceChart t).project_inj on (subset_convexHull ℝ _ x.property) eq
  obtain ⟨v,hv,rv⟩ := hy
  exact D.off_vertices a.val.1 v ((D.gaps a.val.1).order.closedGap_subset _ hv)
    ((rv.trans same).symm ▸ vertex_of_face t.property.1 x.property)

theorem unique_corner (t : CoarseTriangle K) (x : t.val) :
    ∃! v : (D.disks t).rims, x.val ∈ D.tileBody ⟨t,v⟩ := by
  have rim := vertex_on_face_rim t x
  have inFace := subset_convexHull ℝ (t.val:Set R3) x.property
  have rule (v : (D.disks t).rims) : x.val ∈ D.tileBody ⟨t,v⟩ ↔ (faceChart t).project x.val ∈ v.val :=
    (D.body_at_outer_rim ⟨t,v⟩ inFace rim).trans (D.rim_iff ⟨t,v⟩ inFace)
  obtain ⟨v,hv,only⟩ := (D.disks t).unique_rim_at rim (D.vertex_avoids_planar_arc t x)
  exact ⟨v,(rule v).mpr hv,fun w mem => only w ((rule w).mp mem)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
