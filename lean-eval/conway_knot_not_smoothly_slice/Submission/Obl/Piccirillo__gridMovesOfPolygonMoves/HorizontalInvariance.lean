import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalJoining
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HorizontalFamilies

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open Set

namespace HorizontalEvent

variable {V : Type*} {A B : SliceFrame V} (E : HorizontalEvent A B)

private theorem at_critical (v : V) (where_at : A.cycle.level v=E.lower ∨ A.cycle.level v=E.lower+1) :
    (E.leftFamily.frame 0).geometry.altitude v=E.plane E.lower := by
  change (E.leftFamily.frame 0).normal (A.pos v)=_
  rw [E.leftWallNormal,←E.at_left]
  exact where_at.elim (fun eq => congrArg E.plane eq) (fun eq => (congrArg E.plane eq).trans E.contact.symm)

noncomputable def slab : CriticalSlab V where
  geometry := (E.leftFamily.frame 0).geometry
  edge := E.edge
  plane := E.plane
  lower := E.lower
  monotone := E.monotone
  equal := E.contact
  flat := {
    source := E.at_critical _ (E.adjacent.imp And.left And.left)
    target := E.at_critical _ (E.adjacent.elim (fun h => .inr h.2) (fun h => .inl h.2))
    long := A.cycle.long _
    sloped := (E.leftFamily.frame 0).sloped }

theorem leftLabels : E.slab.Occupies 1 A.cycle where
  next := rfl
  source := by
    change A.cycle.level E.edge∈Icc (E.lower*1) ((E.lower+1)*1)
    rcases E.adjacent with ⟨p,_⟩|⟨p,_⟩ <;> simp [p]
  target := by
    change A.cycle.level (A.cycle.next E.edge)∈Icc (E.lower*1) ((E.lower+1)*1)
    rcases E.adjacent with ⟨_,q⟩|⟨_,q⟩ <;> simp [q]
  away v va vb := by
    have na : A.cycle.level v≠A.cycle.level E.edge := E.distinct.ne va
    have nb : A.cycle.level v≠A.cycle.level (A.cycle.next E.edge) := E.distinct.ne vb
    change A.cycle.level v<E.lower*1 ∨ (E.lower+1)*1<A.cycle.level v
    rcases E.adjacent with ⟨p,q⟩|⟨p,q⟩ <;> omega

theorem rightLabels : E.slab.Occupies 1 B.cycle where
  next := E.next.symm
  source := by
    change B.cycle.level E.edge∈_
    rw [E.swap_start]
    exact E.leftLabels.target
  target := by
    change B.cycle.level (A.cycle.next E.edge)∈_
    rw [E.swap_end]
    exact E.leftLabels.source
  away v va vb := by rw [E.fixed v va vb]; exact E.leftLabels.away v va vb

noncomputable def leftApproach : E.slab.Approach A.cycle :=
  ⟨E.leftFamily,E.leftRegular,rfl,E.leftWallHeight,E.leftLabels⟩

noncomputable def rightApproach : E.slab.Approach B.cycle :=
  ⟨E.rightFamily,E.rightRegular,E.wallGeometry.symm,E.rightWallHeight,E.rightLabels⟩

include E in
theorem compatible [Fintype V] [Nonempty V] : A.Compatible B := by
  have meet := CriticalSlab.join_approaches E.leftApproach E.rightApproach (fun v va vb => (E.fixed v va vb).symm)
  have l : E.leftApproach.endpoint=A := E.leftEndpoint
  have r : E.rightApproach.endpoint=B := E.rightEndpoint
  rwa [l,r] at meet

end HorizontalEvent

theorem horizontal_invariance : HorizontalInvariance := fun _ _ _ _ _ event => event.compatible

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
