-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PageCard.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CoarseEdges
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutGraph
import Submission.Obl.Piccirillo__collarTriangulatedRegion.BoundaryEdges

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (triangle_third_vertex)

/-- Pages as incident three-element faces and pages counted by their third
vertex are the same finite incidence data. -/
theorem CoarseEdge.card_pages {K : Mesh} (e : CoarseEdge K) {a b : R3}
    (ab : a ≠ b) (pair : e.val = {a,b}) : Nat.card e.Page = (thirds K a b).ncard := by
  classical
  let page (c : thirds K a b) : e.Page := ⟨⟨{a,b,c.val},c.property.2.2,by
    simp [ab,c.property.1.symm,c.property.2.1.symm]⟩,by simp [pair]⟩
  have inj : Function.Injective page := by
    intro c d eq
    have faces : ({a,b,c.val} : Finset R3) = {a,b,d.val} := congrArg (fun u : e.Page => u.val.val) eq
    have mem : c.val ∈ ({a,b,d.val} : Finset R3) := faces ▸ (by simp)
    exact Subtype.ext (by simpa only [Finset.mem_insert,Finset.mem_singleton,c.property.1,
      c.property.2.1,false_or] using mem)
  have sur : Function.Surjective page := by
    rintro ⟨⟨t,ht,card⟩,sub⟩
    have contain : ({a,b} : Finset R3) ⊆ t := pair ▸ sub
    obtain ⟨c,ca,cb,eq⟩ := triangle_third_vertex card ab (contain (by simp)) (contain (by simp))
    exact ⟨⟨c,ca,cb,eq ▸ ht⟩,Subtype.ext (Subtype.ext eq.symm)⟩
  exact (Nat.card_eq_of_bijective page ⟨inj,sur⟩).symm

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
