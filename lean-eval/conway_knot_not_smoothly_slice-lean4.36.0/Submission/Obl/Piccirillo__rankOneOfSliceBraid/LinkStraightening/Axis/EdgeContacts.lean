-- Adapted from this LOT tree, o154/74d9900 at 74d9900, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/EdgeContacts.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CornerRegions

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh vertex_of_face)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

theorem hit_cases (h : D.Hit) : D.hitTime h ∈ Ioo 0 1 ∨ h = D.pole false h.1 ∨ h = D.pole true h.1 := by
  obtain ⟨i,j⟩ := h
  let P := (D.gaps i).order
  have ht := P.in_interval j
  rcases ht.1.eq_or_lt with eq | pos
  · exact Or.inr (Or.inl (congrArg (Sigma.mk i) (P.time.injective (eq.symm.trans P.first.symm))))
  rcases ht.2.eq_or_lt with eq | neg
  · exact Or.inr (Or.inr (congrArg (Sigma.mk i) (P.time.injective (eq.trans P.last.symm))))
  · exact Or.inl ⟨pos,neg⟩

theorem PolarGaps.subsingleton_at {D : SurfaceCuts K n} {b : Bool} (S : D.PolarGaps b) (i : Fin n) :
    Subsingleton (D.hitEdge (D.pole b i)).Page := by
  rw [S.mark i]
  exact ⟨fun u v => (S.onlyPage u).trans (S.onlyPage v).symm⟩

theorem page_exhaust (e : TwoPage K) {p q : e.val.Page} (diff : p ≠ q) (u : e.val.Page) :
    u = p ∨ u = q := by
  let f := (bothPages e).symm
  have b (x y z : Bool) (ne : x ≠ y) : z = x ∨ z = y := by
    cases x <;> cases y <;> cases z <;> simp_all
  exact (b (f p) (f q) (f u) (f.injective.ne diff)).imp (fun h => f.injective h) (fun h => f.injective h)

/-- Each incident coarse page at a hit is used by a path piece having that
hit as an endpoint. At an interior hit the two used pages are distinct. -/
theorem arc_at_hit (h : D.Hit) (u : (D.hitEdge h).Page)
    (pages : ∀ a : D.Hit, D.hitTime a ∈ Ioo 0 1 → Nat.card (D.hitEdge a).Page = 2)
    (L : D.PolarGaps false) (R : D.PolarGaps true) :
    ∃ a : D.Arc, D.host a = u.val ∧ (h = D.firstHit a ∨ h = D.lastHit a) := by
  rcases D.hit_cases h with mid | left | right
  · obtain ⟨i,j⟩ := h
    let P := (D.gaps i).order
    have p0 : j ≠ 0 := fun eq => mid.1.ne (P.first.symm.trans (congrArg P.time eq.symm))
    have p1 : j ≠ Fin.last ((D.gaps i).cuts.card+1) := fun eq => mid.2.ne ((congrArg P.time eq).trans P.last)
    obtain ⟨l,hl⟩ := Fin.exists_succ_eq.mpr p0
    obtain ⟨r,hr⟩ := Fin.exists_castSucc_eq.mpr p1
    let a : D.Arc := ⟨i,l⟩
    let b : D.Arc := ⟨i,r⟩
    let z : D.Hit := ⟨i,j⟩
    have ea : z = D.firstHit a ∨ z = D.lastHit a := Or.inr (congrArg (Sigma.mk i) hl.symm)
    have eb : z = D.firstHit b ∨ z = D.lastHit b := Or.inl (congrArg (Sigma.mk i) hr.symm)
    have ab : a ≠ b := by
      intro eq
      have lr : l = r := Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq
      have bad := hl.trans hr.symm
      exact (Fin.ne_of_lt l.castSucc_lt_succ) (by simpa [lr] using bad.symm)
    have different : D.endPage a z ea ≠ D.endPage b z eb := by
      intro eq
      have sep := D.trace_disjoint ab (congrArg Subtype.val eq)
      exact Set.disjoint_left.mp sep (D.point_in_trace ea) (D.point_in_trace eb)
    rcases page_exhaust ⟨_,pages z mid⟩ different u with eq | eq
    · exact ⟨a,congrArg Subtype.val eq.symm,ea⟩
    · exact ⟨b,congrArg Subtype.val eq.symm,eb⟩
  · have one : Subsingleton (D.hitEdge h).Page := (congrArg (fun z : D.Hit => Subsingleton (D.hitEdge z).Page) left).mpr
      (L.subsingleton_at h.1)
    let a : D.Arc := ⟨h.1,0⟩
    have eq : h = D.firstHit a ∨ h = D.lastHit a := Or.inl left
    exact ⟨a,congrArg Subtype.val (one.elim (D.endPage a h eq) u),eq⟩
  · have one : Subsingleton (D.hitEdge h).Page := (congrArg (fun z : D.Hit => Subsingleton (D.hitEdge z).Page) right).mpr
      (R.subsingleton_at h.1)
    let a : D.Arc := ⟨h.1,Fin.last (D.gaps h.1).cuts.card⟩
    have eq : h = D.firstHit a ∨ h = D.lastHit a := Or.inr right
    exact ⟨a,congrArg Subtype.val (one.elim (D.endPage a h eq) u),eq⟩

theorem seam_between_hits (e : CoarseEdge K) {x : R3} (hull : x ∈ e.hull) (off : x ∉ K.vertices)
    (avoid : ∀ a : D.Hit, D.point a ≠ x) : ∃ j : D.EdgeGap e, x ∈ D.seam e j := by
  let P := D.edgeOrder e
  have pos := e.coord_interior hull off
  have clear : e.coord x ∉ range P.time := by
    intro member
    rcases P.image.subset member with eq | eq | cut
    · exact pos.1.ne' eq
    · exact pos.2.ne eq
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp cut
    exact avoid a.val ((e.line_coord (D.on_hull e a)).symm.trans ((congrArg e.line eq).trans (e.line_coord hull)))
  obtain ⟨j,hj⟩ := P.covers (Ioo_subset_Icc_self pos)
  exact ⟨j,e.coord x,⟨lt_of_le_of_ne hj.1 (fun eq => clear ⟨_,eq⟩),
    lt_of_le_of_ne hj.2 (fun eq => clear ⟨_,eq.symm⟩)⟩,e.line_coord hull⟩

theorem seam_populated (e : CoarseEdge K) (j : D.EdgeGap e) (u : e.Page)
    (free : D.region (D.seamTile e j u) ∉ range D.cornerRegion) : Nonempty (D.OnEdge e) := by
  by_contra! none
  have empty : (D.edgeCuts e).card = 0 := by rw [D.edgeCuts_card,Nat.card_of_isEmpty]
  have jj := j.isLt
  have zero : j.castSucc = 0 := Fin.ext (show j.val = 0 by omega)
  have start := (congrArg (D.edgeOrder e).time zero).trans (D.edgeOrder e).first
  have h0 : (0:ℝ) ∈ (D.edgeOrder e).closedGap j :=
    ⟨start.le,((D.edgeOrder e).in_interval _).1⟩
  have old : e.first ∈ K.vertices := vertex_of_face e.property.1 (e.ends.2 ▸ by simp)
  have hit : e.first ∈ D.closedSeam e j := ⟨0,h0,AffineMap.lineMap_apply_zero ..⟩
  exact free (D.vertex_region old (D.rim_sub_body _ (D.closedSeam_on_tile e j u hit)))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
