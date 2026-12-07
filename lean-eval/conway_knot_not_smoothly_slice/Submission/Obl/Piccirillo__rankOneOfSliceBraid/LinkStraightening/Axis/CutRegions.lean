-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CutRegions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RegionIncidence
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.EdgeNeighbors

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

def firstHit (a : D.Arc) : D.Hit := ⟨a.1,a.2.castSucc⟩
def lastHit (a : D.Arc) : D.Hit := ⟨a.1,a.2.succ⟩
abbrev hosted (a : D.Arc) : D.InFace (D.host a) := ⟨a,rfl⟩

theorem actual_crosscut (a : D.Arc) : IsCrosscut (frontier (faceChart (D.host a)).body)
    (D.planeArc _ (D.hosted a)) ((faceChart (D.host a)).project (D.point (D.firstHit a)))
      ((faceChart (D.host a)).project (D.point (D.lastHit a))) := by
  obtain ⟨i,j⟩ := a
  have h := (D.gaps i).proper_subarc (D.continuous i) (D.injective i) (D.polygonal i)
    (D.start i) (D.finish i) (D.off_vertices i) j (faceChart (D.host ⟨i,j⟩))
  rw [Set.image_comp] at h
  exact h

theorem all_proper (t : CoarseTriangle K) (Q : Set Plane) (hQ : Q ∈ D.cutSet t) :
    ∃ p q, IsCrosscut (frontier (faceChart t).body) Q p q := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hQ
  exact D.proper t a

theorem all_apart (t : CoarseTriangle K) (a : D.InFace t) (Q : Set Plane)
    (hQ : Q ∈ D.cutSet t) (ne : Q ≠ D.planeArc t a) : Disjoint (D.planeArc t a) Q := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hQ
  exact D.planeArc_disjoint t (fun eq => ne (congrArg _ eq.symm))

def touches (a : D.Arc) (v : (D.disks (D.host a)).rims) : Prop :=
  D.planeArc _ (D.hosted a) ⊆ v.val

noncomputable def arcRegions (a : D.Arc) : Set D.Region :=
  {r | ∃ v : (D.disks (D.host a)).rims, D.touches a v ∧ D.region ⟨D.host a,v⟩ = r}

theorem point_in_trace {a : D.Arc} {h : D.Hit} (endpt : h = D.firstHit a ∨ h = D.lastHit a) :
    D.point h ∈ D.trace a := by
  rcases endpt with rfl | rfl
  · exact mem_image_of_mem _ (left_mem_Icc.mpr ((D.gaps a.1).order.increasing a.2).le)
  · exact mem_image_of_mem _ (right_mem_Icc.mpr ((D.gaps a.1).order.increasing a.2).le)

def endPage (a : D.Arc) (h : D.Hit) (endpt : h = D.firstHit a ∨ h = D.lastHit a) :
    (D.hitEdge h).Page :=
  ⟨D.host a,(D.hitEdge h).subset_of_incident (D.point_off h) (D.in_hitEdge h)
    (D.host a).property.1 (D.trace_in_face a (D.point_in_trace endpt))⟩

abbrev selfHit (h : D.Hit) : D.OnEdge (D.hitEdge h) := ⟨h,rfl⟩

noncomputable def nextTo (h : D.Hit) : D.Neighbors (D.hitEdge h) (D.selfHit h) :=
  D.neighbors _ _

/-- At either end of an actual subarc, the only two tiles containing it
are the owners of the two adjacent intervals in its incident coarse page. -/
theorem touches_at_end (fin : K.faces.Finite) (a : D.Arc) (h : D.Hit)
    (endpt : h = D.firstHit a ∨ h = D.lastHit a) (v : (D.disks (D.host a)).rims) :
    D.touches a v ↔ v = D.owner _ (D.nextTo h).before (D.endPage a h endpt) ∨
      v = D.owner _ (D.nextTo h).after (D.endPage a h endpt) := by
  let e := D.hitEdge h
  let u := D.endPage a h endpt
  let N := D.nextTo h
  let T := faceChart (D.host a)
  let P := D.planeArc _ (D.hosted a)
  let z := T.project (D.point h)
  let z₁ := T.project (D.point (D.firstHit a))
  let z₂ := T.project (D.point (D.lastHit a))
  have actual : IsCrosscut (frontier T.body) P z₁ z₂ := D.actual_crosscut a
  have member : P ∈ D.cutSet (D.host a) := Finset.mem_image_of_mem _ (Finset.mem_univ (D.hosted a))
  have atEnd : z = z₁ ∨ z = z₂ := endpt.imp (congrArg (fun w => T.project (D.point w)))
    (congrArg (fun w => T.project (D.point w)))
  obtain ⟨L,l,R,r,_,_,_,pL,pR,onL,onR,only⟩ := (D.disks (D.host a)).seam_crossing actual member
    atEnd (D.all_proper _) (D.all_apart _ (D.hosted a))
    (D.planarSeam_connected e N.before u) (D.planarSeam_connected e N.after u)
    (D.planarSeam_rim e N.before u) (D.planarSeam_rim e N.after u)
    (D.planarSeam_clear e N.before u) (D.planarSeam_clear e N.after u) (N.near D fin u)
  have agree (j : D.EdgeGap e) (J : Set Plane)
      (on : ∀ x ∈ D.planarSeam e j u, (D.disks (D.host a)).rims.filter (x ∈ ·) = {J}) :
      (D.owner e j u).val = J := by
    obtain ⟨x,hx⟩ := (D.planarSeam_connected e j u).nonempty
    exact Finset.singleton_inj.mp (((D.exists_seam_owner e j u).choose_spec.2.2 x hx).symm.trans (on x hx))
  have before := agree N.before L onL
  have after := agree N.after R onR
  constructor
  · intro covers
    obtain ⟨x,hx⟩ := actual.arc.isConnected_diff.nonempty
    have mem : v.val ∈ (D.disks (D.host a)).rims.filter (x ∈ ·) :=
      Finset.mem_filter.mpr ⟨v.property,covers hx.1⟩
    rw [only x hx] at mem
    rcases Finset.mem_insert.mp mem with eq | eq
    · exact Or.inl (Subtype.ext (eq.trans before.symm))
    · exact Or.inr (Subtype.ext ((Finset.mem_singleton.mp eq).trans after.symm))
  · rintro (rfl | rfl)
    · change P ⊆ (D.owner e N.before u).val
      rwa [before]
    · change P ⊆ (D.owner e N.after u).val
      rwa [after]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
