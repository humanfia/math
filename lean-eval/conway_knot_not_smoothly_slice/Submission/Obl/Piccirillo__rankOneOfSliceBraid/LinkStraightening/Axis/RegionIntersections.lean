-- Adapted from this LOT tree, o154 at 1dcdb8e, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RegionIntersections.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamPointCases
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SingleSides

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts.ParallelRegion

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

variable {K : Mesh} {n : ℕ} {D : SurfaceCuts K n} {L : D.PolarGaps false} {R : D.PolarGaps true}
    (P : D.ParallelRegion L R) (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)

include fin pages

private theorem at_cut_endpoint (h : D.Hit) (p q : (D.hitEdge h).Page)
    (v : (D.disks p.val).rims) (w : (D.disks q.val).rims)
    (ne : (⟨p.val,v⟩ : D.Tile) ≠ ⟨q.val,w⟩)
    (rv : D.region ⟨p.val,v⟩ = P.component) (rw : D.region ⟨q.val,w⟩ = P.component)
    (hv : D.point h ∈ D.tileBody ⟨p.val,v⟩) (hw : D.point h ∈ D.tileBody ⟨q.val,w⟩) :
    ∃ g : D.GluedSeam, s(D.side g false,D.side g true) = s(⟨p.val,v⟩,⟨q.val,w⟩) ∧
      D.point h ∈ D.closedSeam g.1.val g.2 := by
  let e := D.hitEdge h
  let i := (D.nextTo h).before
  let j := (D.nextTo h).after
  have count := D.pages_on_populated e ⟨D.selfHit h⟩ pages L R
  have labels (k : D.EdgeGap e) : D.region (D.seamTile e k p) = D.region (D.seamTile e k q) := by
    rcases count with two | one
    · exact D.same_region ⟨e,two⟩ k p q
    · rw [one.elim p q]
  have no : ¬ (D.region (D.seamTile e i p) = P.component ∧ D.region (D.seamTile e j p) = P.component) := by
    rintro ⟨left,right⟩
    obtain ⟨r,hits,other⟩ := P.other_neighbor fin pages h p
    rcases hits with lo | hi
    · exact other (lo.trans left)
    · exact other (hi.trans right)
  have assemble (k : D.EdgeGap e) (vk : v = D.owner e k p) (wk : w = D.owner e k q)
      (contains : D.point h ∈ D.closedSeam e k) : ∃ g : D.GluedSeam,
      s(D.side g false,D.side g true) = s(⟨p.val,v⟩,⟨q.val,w⟩) ∧ D.point h ∈ D.closedSeam g.1.val g.2 := by
    obtain ⟨g,pair,eh⟩ := D.glued_seam_of_owners e count k p q _ _ ne
      (congrArg (Sigma.mk p.val) vk) (congrArg (Sigma.mk q.val) wk)
    exact ⟨g,pair,eh.symm ▸ contains⟩
  have onP (k : D.EdgeGap e) (vk : v = D.owner e k p) : D.region (D.seamTile e k p) = P.component :=
    (congrArg (fun z => D.region (⟨p.val,z⟩ : D.Tile)) vk).symm.trans rv
  have onQ (k : D.EdgeGap e) (wk : w = D.owner e k q) : D.region (D.seamTile e k q) = P.component :=
    (congrArg (fun z => D.region (⟨q.val,z⟩ : D.Tile)) wk).symm.trans rw
  have both := D.hit_on_neighbors h
  rcases D.owner_at_hit fin pages L R h p v hv with vi | vj <;>
    rcases D.owner_at_hit fin pages L R h q w hw with wi | wj
  · exact assemble i vi wi both.1
  · exact (no ⟨onP i vi,(labels j).trans (onQ j wj)⟩).elim
  · exact (no ⟨(labels i).trans (onQ i wi),onP j vj⟩).elim
  · exact assemble j vj wj both.2

/-- Every contact of two distinct tiles of the selected component lies
on a glued seam having precisely those tiles as its two sides. -/
theorem common_seam (v w : D.Tile) (ne : v ≠ w)
    (rv : D.region v = P.component) (rw : D.region w = P.component)
    (x : R3) (hv : x ∈ D.tileBody v) (hw : x ∈ D.tileBody w) :
    ∃ g : D.GluedSeam, s(D.side g false,D.side g true) = s(v,w) ∧ x ∈ D.closedSeam g.1.val g.2 := by
  classical
  obtain ⟨s,v⟩ := v
  obtain ⟨t,w⟩ := w
  have sv := D.body_in_triangle ⟨s,v⟩ hv
  have tw := D.body_in_triangle ⟨t,w⟩ hw
  have free : x ∉ K.vertices := fun hx => P.free (rv ▸ D.vertex_region hx hv)
  by_cases edge : x ∈ edgeSkeleton K
  · by_cases marked : ∃ h : D.Hit, D.point h = x
    · obtain ⟨h,rfl⟩ := marked
      let e := D.hitEdge h
      let p : e.Page := ⟨s,e.subset_of_incident (D.point_off h) (D.in_hitEdge h) s.property.1 sv⟩
      let q : e.Page := ⟨t,e.subset_of_incident (D.point_off h) (D.in_hitEdge h) t.property.1 tw⟩
      exact P.at_cut_endpoint fin pages h p q v w ne rv rw hv hw
    · obtain ⟨e,xe⟩ := edge_at_skeleton edge free
      obtain ⟨k,hk⟩ := D.seam_between_hits e xe free (fun h eq => marked ⟨h,eq⟩)
      let p : e.Page := ⟨s,e.subset_of_incident free xe s.property.1 sv⟩
      let q : e.Page := ⟨t,e.subset_of_incident free xe t.property.1 tw⟩
      have vk := (D.body_at_open_seam e k p v hk).mp hv
      have wk := (D.body_at_open_seam e k q w hk).mp hw
      have ve : (⟨s,v⟩ : D.Tile) = D.seamTile e k p := congrArg (Sigma.mk s) vk
      have we : (⟨t,w⟩ : D.Tile) = D.seamTile e k q := congrArg (Sigma.mk t) wk
      have lab : D.region (D.seamTile e k p) = P.component := (congrArg D.region ve).symm.trans rv
      have pop := D.seam_populated e k p (fun corner => P.free (lab ▸ corner))
      obtain ⟨g,sg,cg⟩ := D.glued_seam_of_owners e (D.pages_on_populated e pop pages L R) k p q _ _ ne ve we
      exact ⟨g,sg,cg.symm ▸ image_mono Ioo_subset_Icc_self hk⟩
  · obtain rfl := same_triangle_away_from_edges s t sv tw edge
    have diff : v ≠ w := fun e => ne (congrArg (Sigma.mk s) e)
    have rim := D.same_face_collision s v w diff hv hw
    obtain ⟨a,eq,hx⟩ := (D.tile_rim_location ⟨s,v⟩ rim).resolve_left edge
    change D.host a = s at eq
    subst s
    exact (diff (P.unique_on_cut fin pages a ((D.body_on_cut a v hx).mp hv)
      ((D.body_on_cut a w hx).mp hw) rv rw)).elim

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts.ParallelRegion
