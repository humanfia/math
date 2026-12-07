-- Adapted from this LOT tree, o154/74d9900 at 74d9900, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SingleSides.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ParallelRegions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.EdgeContacts
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.TileContacts

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} {D : SurfaceCuts K n} {L : D.PolarGaps false} {R : D.PolarGaps true}

namespace ParallelRegion

variable (P : D.ParallelRegion L R) (fin : K.faces.Finite)
  (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)

include fin pages

theorem selected_paths (a : D.Arc) : P.component ∈ D.arcRegions a ↔ a.1 = P.low ∨ a.1 = P.high := by
  rw [D.pole_labels fin pages L a.1 a.2]
  change (P.component = L.label a.1.castSucc ∨ P.component = L.label a.1.succ) ↔ _
  have fst : P.component = L.label a.1.castSucc ↔ a.1 = P.high :=
    eq_comm.trans ((P.left _).trans (by rw [P.next]; exact Fin.castSucc_inj))
  have snd : P.component = L.label a.1.succ ↔ a.1 = P.low := eq_comm.trans ((P.left _).trans Fin.succ_inj)
  rw [fst,snd,or_comm]

/-- Among the two regions on any subarc there is always one outside the
selected component. This excludes self-contact of the component along a slit. -/
theorem other_side (a : D.Arc) : ∃ r ∈ D.arcRegions a, r ≠ P.component := by
  rw [D.pole_labels fin pages L a.1 a.2]
  by_cases eq : L.label a.1.castSucc = P.component
  · exact ⟨_,Or.inr rfl,fun h => (ne_of_lt a.1.castSucc_lt_succ) (((P.left _).mp eq).trans ((P.left _).mp h).symm)⟩
  · exact ⟨_,Or.inl rfl,eq⟩

theorem unique_on_cut (a : D.Arc) {v w : (D.disks (D.host a)).rims}
    (tv : D.touches a v) (tw : D.touches a w)
    (rv : D.region ⟨D.host a,v⟩ = P.component) (rw : D.region ⟨D.host a,w⟩ = P.component) : v = w := by
  obtain ⟨r,⟨z,tz,rz⟩,different⟩ := P.other_side fin pages a
  let h := D.firstHit a
  have ep : h = D.firstHit a ∨ h = D.lastHit a := Or.inl rfl
  have select (y) := (D.touches_at_end fin a h ep y).mp
  by_contra ne
  have one : z = v ∨ z = w := by
    rcases select v tv with hv | hv <;> rcases select w tw with hw | hw
    · exact (ne (hv.trans hw.symm)).elim
    · exact (select z tz).imp (fun hz => hz.trans hv.symm) (fun hz => hz.trans hw.symm)
    · exact (select z tz).symm.imp (fun hz => hz.trans hv.symm) (fun hz => hz.trans hw.symm)
    · exact (ne (hv.trans hw.symm)).elim
  rcases one with rfl | rfl
  · exact different (rz.symm.trans rv)
  · exact different (rz.symm.trans rw)

theorem other_neighbor (h : D.Hit) (u : (D.hitEdge h).Page) :
    ∃ r ∈ D.neighboringRegions h u, r ≠ P.component := by
  obtain ⟨a,same,ep⟩ := D.arc_at_hit h u pages L R
  have host : D.endPage a h ep = u := Subtype.ext same
  rw [← host,← D.arcRegions_at_end fin a h ep]
  exact P.other_side fin pages a

end ParallelRegion

variable (D)

theorem owner_at_hit (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
    (L : D.PolarGaps false) (R : D.PolarGaps true)
    (h : D.Hit) (u : (D.hitEdge h).Page) (v : (D.disks u.val).rims)
    (member : D.point h ∈ D.tileBody ⟨u.val,v⟩) :
    v = D.owner _ (D.nextTo h).before u ∨ v = D.owner _ (D.nextTo h).after u := by
  obtain ⟨a,same,ep⟩ := D.arc_at_hit h u pages L R
  have host : u = D.endPage a h ep := Subtype.ext same.symm
  subst u
  exact (D.touches_at_end fin a h ep v).mp ((D.body_on_cut a v (D.point_in_trace ep)).mp member)

theorem hit_on_neighbors (h : D.Hit) :
    D.point h ∈ D.closedSeam _ (D.nextTo h).before ∧ D.point h ∈ D.closedSeam _ (D.nextTo h).after := by
  let N := D.nextTo h
  let e := D.hitEdge h
  let Q := D.edgeOrder e
  have mark : Q.time N.before.succ = e.coord (D.point h) := N.mark
  have next : Q.time N.after.castSucc = e.coord (D.point h) := (congrArg Q.time N.adjacent).symm.trans mark
  have eq := e.line_coord (D.in_hitEdge h)
  exact ⟨⟨_,⟨(Q.increasing _).le.trans mark.le,mark.ge⟩,eq⟩,
    ⟨_,⟨next.le,next.ge.trans (Q.increasing _).le⟩,eq⟩⟩

theorem pages_on_populated (e : CoarseEdge K) (hit : Nonempty (D.OnEdge e))
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
    (L : D.PolarGaps false) (R : D.PolarGaps true) : Nat.card e.Page = 2 ∨ Subsingleton e.Page := by
  obtain ⟨⟨h,rfl⟩⟩ := hit
  rcases D.hit_cases h with m | eq | eq
  · exact Or.inl (pages h m)
  · exact Or.inr ((congrArg (fun z : D.Hit => Subsingleton (D.hitEdge z).Page) eq).mpr (L.subsingleton_at h.1))
  · exact Or.inr ((congrArg (fun z : D.Hit => Subsingleton (D.hitEdge z).Page) eq).mpr (R.subsingleton_at h.1))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
