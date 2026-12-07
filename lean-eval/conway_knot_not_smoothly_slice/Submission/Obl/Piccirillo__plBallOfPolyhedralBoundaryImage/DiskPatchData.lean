-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskPatchData.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CappedSurface

open Set Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskDivision

variable {S C : Set R3} {J : Moise.PolygonalCircle} {u : DiskPlane → R3}

/-- Removing a cap that touches a divided sphere exactly at the rim leaves the
connected open portion of each disk, dense in that closed disk. -/
theorem free_patch (D : DiskDivision S J u) (hC : S ∩ C = u '' J.carrier) (i : Bool) :
    IsPreconnected (D.side i \ C) ∧ closure (D.side i \ C) = D.side i := by
  have eq : D.side i \ C = D.side i \ u '' J.carrier := by
    rw [← hC]
    ext x
    exact ⟨fun h => ⟨h.1,fun hc => h.2 hc.2⟩,fun h => ⟨h.1,fun hc => h.2 ⟨D.side_subset i h.1,hc⟩⟩⟩
  rw [eq]
  exact ⟨(D.free_side i).1.isPreconnected,(D.free_side i).2⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskDivision
