-- Adapted from this LOT tree, o154/74d9900 at 74d9900, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ExposedRim.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SingleSides

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

/-- The part of the selected polygon boundaries that survives gluing.
The two neighboring tiles of each glued seam belong to the same component. -/
noncomputable def exposed (r : D.Region) : Set R3 :=
  {x | ∃ v : D.Tile, D.region v = r ∧ x ∈ D.tileRim v ∧
    ∀ (g : D.GluedSeam) (b : Bool), D.side g b = v → x ∉ D.seam g.1.val g.2}

noncomputable def pairRim (lo hi : Fin n) : Set R3 :=
  D.path lo '' Icc 0 1 ∪ D.path hi '' Icc 0 1 ∪
    (segment ℝ (D.point (D.pole false lo)) (D.point (D.pole false hi)) ∪
     segment ℝ (D.point (D.pole true lo)) (D.point (D.pole true hi)))

theorem region_at_trace (a : D.Arc) (v : D.Tile) (host : D.host a = v.1) {x : R3}
    (on : x ∈ D.trace a) (member : x ∈ D.tileBody v) : D.region v ∈ D.arcRegions a := by
  obtain ⟨t,w⟩ := v
  change D.host a = t at host
  subst t
  exact ⟨w,(D.body_on_cut a w on).mp member,rfl⟩

theorem exposed_seam (r : D.Region) (v : D.Tile) (own : D.region v = r) {x : R3}
    (rim : x ∈ D.tileRim v) (keep : ∀ (g : D.GluedSeam) (b : Bool), D.side g b = v → x ∉ D.seam g.1.val g.2)
    (e : CoarseEdge K) (j : D.EdgeGap e) (seam : x ∈ D.seam e j) (off : x ∉ K.vertices) :
    ¬ Nat.card e.Page = 2 ∧ ∃ p : e.Page, D.seamTile e j p = v ∧ D.region (D.seamTile e j p) = r := by
  have bx := D.rim_sub_body v rim
  let p : e.Page := ⟨v.1,e.subset_of_incident off (D.seam_hull e j seam) v.1.property.1 (D.body_in_triangle v bx)⟩
  have owner := (D.body_at_open_seam e j p v.2 seam).mp bx
  have val : D.seamTile e j p = v := congrArg (Sigma.mk v.1) owner.symm
  refine ⟨fun two => ?_,p,val,(congrArg D.region val).trans own⟩
  let g : D.GluedSeam := ⟨⟨e,two⟩,j⟩
  obtain ⟨b,eq⟩ := (bothPages g.1).surjective p
  exact keep g b ((congrArg (D.seamTile e j) eq).trans val) seam

theorem PolarGaps.gap_exposed {D : SurfaceCuts K n} {b : Bool} (S : D.PolarGaps b) (k : Fin (n+1))
    (free : S.label k ∉ range D.cornerRegion) : D.closedSeam S.edge (S.gaps k) ⊆ D.exposed (S.label k) := by
  intro x hx
  let v := D.seamTile S.edge (S.gaps k) S.page
  have rim := D.closedSeam_on_tile S.edge (S.gaps k) S.page hx
  have off : x ∉ K.vertices := fun old => free (D.vertex_region old (D.rim_sub_body v rim))
  refine ⟨v,rfl,rim,fun g _ _ inSeam => ?_⟩
  have eq := g.1.val.unique off (D.seam_hull _ _ inSeam) (D.closedSeam_hull _ _ hx)
  have one : Subsingleton S.edge.Page := ⟨fun u v => (S.onlyPage u).trans (S.onlyPage v).symm⟩
  have singles := (congrArg (fun k : CoarseEdge K => Subsingleton k.Page) eq).mpr one
  exact Bool.false_ne_true ((bothPages g.1).injective (singles.elim _ _))

/-- An unglued coarse edge containing any path contact is one of the two
polar edges. The extreme gaps on untouched edges reach a coarse vertex. -/
theorem nonglued_edge {e : CoarseEdge K} (hit : Nonempty (D.OnEdge e)) (single : ¬ Nat.card e.Page = 2)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
    (L : D.PolarGaps false) (R : D.PolarGaps true) : e = L.edge ∨ e = R.edge := by
  obtain ⟨⟨h,rfl⟩⟩ := hit
  rcases D.hit_cases h with mid | eq | eq
  · exact (single (pages h mid)).elim
  · exact Or.inl ((congrArg D.hitEdge eq).trans (L.mark h.1))
  · exact Or.inr ((congrArg D.hitEdge eq).trans (R.mark h.1))

namespace ParallelRegion

variable {D} {L : D.PolarGaps false} {R : D.PolarGaps true} (P : D.ParallelRegion L R)
    (fin : K.faces.Finite) (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
include fin pages

theorem exposed_path {i : Fin n} (which : i = P.low ∨ i = P.high) :
    D.path i '' Icc 0 1 ⊆ D.exposed P.component := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨j,gap⟩ := (D.gaps i).order.covers ht
  let a : D.Arc := ⟨i,j⟩
  obtain ⟨v,touch,reg⟩ := (P.selected_paths fin pages a).mpr which
  have trace : D.path i t ∈ D.trace a := mem_image_of_mem _ gap
  exact ⟨⟨D.host a,v⟩,reg,D.trace_on_tile a v touch trace,fun g _ _ hg =>
    Set.disjoint_left.mp (D.seam_clear _ _ i) hg (mem_image_of_mem _ ht)⟩

theorem exposed_paths_of_trace (a : D.Arc) (v : D.Tile) (own : D.region v = P.component)
    (host : D.host a = v.1) {x : R3} (hx : x ∈ D.trace a) (body : x ∈ D.tileBody v) :
    x ∈ D.path P.low '' Icc 0 1 ∪ D.path P.high '' Icc 0 1 := by
  have regions := D.region_at_trace a v host hx body
  rw [own] at regions
  have all : x ∈ D.path a.1 '' Icc 0 1 := image_mono ((D.gaps a.1).order.closedGap_subset a.2) hx
  rcases (P.selected_paths fin pages a).mp regions with lo | hi
  · exact Or.inl (lo ▸ all)
  · exact Or.inr (hi ▸ all)

/-- The entire exposed boundary of the selected tree consists of the two
consecutive paths and their two actual polar connectors. -/
theorem exposed_eq : D.exposed P.component = D.pairRim P.low P.high := by
  have chosen (b : Bool) (S : D.PolarGaps b) (criterion : ∀ k, S.label k = P.component ↔ k = P.low.succ)
      (j : D.EdgeGap S.edge) (q : S.edge.Page) (owner : D.region (D.seamTile S.edge j q) = P.component)
      {x : R3} (hit : x ∈ D.seam S.edge j) :
      x ∈ segment ℝ (D.point (D.pole b P.low)) (D.point (D.pole b P.high)) := by
    let k := S.gaps.symm j
    have lab : S.label k = P.component := by
      change D.region (D.seamTile S.edge (S.gaps (S.gaps.symm j)) S.page) = P.component
      rw [S.gaps.apply_symm_apply,← S.onlyPage q]
      exact owner
    have gap : S.gaps P.low.succ = j := ((criterion k).mp lab) ▸ S.gaps.apply_symm_apply j
    have atClosed : x ∈ D.closedSeam S.edge (S.gaps P.low.succ) :=
      gap.symm ▸ image_mono Ioo_subset_Icc_self hit
    exact S.connector P.low P.high P.next ▸ atClosed
  apply subset_antisymm
  · rintro x ⟨v,own,xr,keep⟩
    have xb := D.rim_sub_body v xr
    have free : x ∉ K.vertices := fun old => P.free (own ▸ D.vertex_region old xb)
    rcases D.tile_rim_location v xr with sk | ⟨a,host,hit⟩
    · obtain ⟨e,hull⟩ := edge_at_skeleton sk free
      by_cases hh : ∃ h : D.Hit, D.point h = x
      · obtain ⟨h,rfl⟩ := hh
        let p : (D.hitEdge h).Page := ⟨v.1,(D.hitEdge h).subset_of_incident free (D.in_hitEdge h)
          v.1.property.1 (D.body_in_triangle v xb)⟩
        obtain ⟨a,eq,ep⟩ := D.arc_at_hit h p pages L R
        exact Or.inl (P.exposed_paths_of_trace fin pages a v own eq (D.point_in_trace ep) xb)
      · obtain ⟨j,hj⟩ := D.seam_between_hits e hull free (not_exists.mp hh)
        obtain ⟨single,p,_,owner⟩ := D.exposed_seam P.component v own xr keep e j hj free
        obtain left | right := D.nonglued_edge (D.seam_populated e j p (owner ▸ P.free)) single pages L R
        · subst e
          exact Or.inr (Or.inl (chosen false L P.left j p owner hj))
        · subst e
          exact Or.inr (Or.inr (chosen true R P.right j p owner hj))
    · exact Or.inl (P.exposed_paths_of_trace fin pages a v own host hit xb)
  · have connector (b : Bool) (S : D.PolarGaps b) (label : S.label P.low.succ = P.component) :
        segment ℝ (D.point (D.pole b P.low)) (D.point (D.pole b P.high)) ⊆ D.exposed P.component := by
      rw [← S.connector P.low P.high P.next,← label]
      exact S.gap_exposed _ (label ▸ P.free)
    exact union_subset (union_subset (P.exposed_path fin pages (Or.inl rfl)) (P.exposed_path fin pages (Or.inr rfl)))
      (union_subset (connector false L ((P.left _).mpr rfl)) (connector true R ((P.right _).mpr rfl)))

end ParallelRegion
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
