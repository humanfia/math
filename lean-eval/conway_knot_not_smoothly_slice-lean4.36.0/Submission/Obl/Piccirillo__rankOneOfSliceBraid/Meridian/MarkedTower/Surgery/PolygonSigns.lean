-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PolygonSigns.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PolygonSigns.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PolygonSigns.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PolygonCollars
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.OrientTube

/-! The coorientation of an entire component from a transverse test on one edge. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (DiskPlane)
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

noncomputable section

/-- A continuous signed transverse coordinate which vanishes exactly on the
marked rim and takes both signs near the rim coorients its whole source collar.
One test across an interior point of one polygon edge is sufficient. -/
theorem polygon_collar_sign (J : PolygonalCircle) {U : Set DiskPlane} {h : DiskPlane → ℝ}
    (op : IsOpen U) (contains : J.carrier ⊆ U) (cont : ContinuousOn h U)
    (zeros : ∀ x ∈ U, h x = 0 ↔ x ∈ J.carrier)
    (crosses : ∀ W : Set DiskPlane, IsOpen W → J.carrier ⊆ W → W ⊆ U →
      (∃ x ∈ W, h x < 0) ∧ (∃ y ∈ W, 0 < h y)) :
    ∃ (W : Set DiskPlane) (keep : Bool), IsOpen W ∧ J.carrier ⊆ W ∧ W ⊆ U ∧
      ∀ x ∈ W, (x ∈ J.closedRegion → orientedAxis keep (h x) ≤ 0) ∧
        (x ∉ J.closedRegion → 0 ≤ orientedAxis keep (h x)) := by
  obtain ⟨W,ow,jw,wu,inner,outer⟩ := polygon_collar J op contains
  have inside {x : DiskPlane} (hx : x ∈ W) (nz : h x ≠ 0) (cap : x ∈ J.closedRegion) :
      x ∈ interior J.closedRegion := by
    by_contra out
    exact nz ((zeros x (wu hx)).mpr (J.frontier_closedRegion ▸ ⟨subset_closure cap,out⟩))
  have separate (S : Set DiskPlane) (sub : S ⊆ W) (connected : IsPreconnected S)
      (away : Disjoint S J.carrier) (u v : DiskPlane) (hu : u ∈ S) (hv : v ∈ S) (neg : h u < 0)
      (pos : 0 < h v) : False := by
    obtain ⟨z,hz,eq⟩ := connected.intermediate_value hu hv (cont.mono (sub.trans wu)) ⟨neg.le,pos.le⟩
    exact disjoint_left.mp away hz ((zeros z (wu (sub hz))).mp eq)
  have fa : Disjoint (W ∩ interior J.closedRegion) J.carrier :=
    disjoint_left.mpr fun x h hr => (J.frontier_closedRegion.symm ▸ hr).2 h.2
  have fb : Disjoint (W \ J.closedRegion) J.carrier :=
    disjoint_left.mpr fun x h hr => h.2 (J.isCompact_closedRegion.isClosed.frontier_subset (J.frontier_closedRegion.symm ▸ hr))
  have opposite (u v : DiskPlane) (hu : u ∈ W) (hv : v ∈ W) (neg : h u < 0) (pos : 0 < h v) :
      u ∈ J.closedRegion ↔ v ∉ J.closedRegion := by
    constructor
    · intro a b
      exact separate _ inter_subset_left inner fa u v ⟨hu,inside hu neg.ne a⟩ ⟨hv,inside hv pos.ne' b⟩ neg pos
    · intro b
      by_contra a
      exact separate _ sdiff_subset outer fb u v ⟨hu,a⟩ ⟨hv,b⟩ neg pos
  obtain ⟨⟨n,hn,neg⟩,⟨p,hp,pos⟩⟩ := crosses W ow jw wu
  by_cases outside : p ∉ J.closedRegion
  · have nin := (opposite n p hn hp neg pos).mpr outside
    refine ⟨W,true,ow,jw,wu,fun x hx => ?_⟩
    constructor
    · exact fun cap => le_of_not_gt fun positive => (opposite n x hn hx neg positive).mp nin cap
    · exact fun out => le_of_not_gt fun negative => out ((opposite x p hx hp negative pos).mpr outside)
  · have pin : p ∈ J.closedRegion := not_not.mp outside
    have nout : n ∉ J.closedRegion := fun z => (opposite n p hn hp neg pos).mp z pin
    refine ⟨W,false,ow,jw,wu,fun x hx => ?_⟩
    constructor
    · intro cap
      exact neg_nonpos.mpr (le_of_not_gt (fun negative => (opposite x p hx hp negative pos).mp cap pin))
    · intro out
      exact neg_nonneg.mpr (le_of_not_gt (fun positive => nout ((opposite n x hn hx neg positive).mpr out)))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
