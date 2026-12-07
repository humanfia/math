-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ExtendPairings.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ExtendPairings.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ExtendPairings.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PairedIndex
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PlaneCap

/-! Extend the paired PL markings from the actual source polygons across their disks. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas DiskPlane)
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

noncomputable section

variable {I Y V : Type*} {p : V → V} {f : DiskPlane → Y}

/-- Build the nested family on the actual source polygons and the designated
outer polygon. -/
def PairedIndex.polygons (A : PairedIndex V p) (outer : PolygonalCircle) (C : V → PolygonalCircle)
    (inside : ∀ i, (C i).closedRegion ⊆ interior outer.closedRegion)
    (disjoint : Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier)) :
    NestedPolygons (A.Orbit × Bool) where
  polygon := Option.elim' outer (C ∘ A.name)
  within i := inside (A.name i)
  apart i j ne := @disjoint (A.name i) (A.name j) (A.name.injective.ne ne)

/-- The prescribed rim correspondence need only be marked in one direction
at each label; its inverse supplies the socket-to-child correspondence. -/
theorem paired_caps_of_marked_rims (J : NestedPolygons (I × Bool))
    (mark : ∀ i, J.rim (some i) ≃ₜ J.rim (some (partner I i)))
    (inverseAffine : ∀ i, ChartFormulas (mark i).symm)
    (value : ∀ i (x : J.rim (some i)), f x.val = f (mark i x).val)
    (inj : ∀ i, InjOn f (J.rim (some i)))
    (cross : ∀ x ∈ J.cap none, ∀ y ∈ J.cap none, f x = f y → x ≠ y →
      ∃ i, x ∈ J.rim (some i) ∧ y ∈ J.rim (some (partner I i))) : Nonempty (PairedCaps J f) := by
  choose d extendsRim fw _ using fun i => extend_rim_homeomorph _ _ (mark i).symm (inverseAffine i)
  refine ⟨⟨d,fw,?_,?_,inj,cross⟩⟩
  · intro i x hx
    exact extendsRim i x hx ▸ ((mark i).symm ⟨x.val,hx⟩).property
  · intro i x hx
    let z : J.rim (some (partner I i)) := ⟨x.val,hx⟩
    exact (congrArg f (extendsRim i x hx)).trans ((value i ((mark i).symm z)).trans
      (congrArg (fun t : J.rim (some (partner I i)) => f t.val) ((mark i).apply_symm_apply z)))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
