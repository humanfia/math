import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.EdgeDiskFusion
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.EdgeSurface.TubeStraightening
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RecoverPlacedDisk

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Lib.BraidLee Lib.RibbonPresentation

/-- The actual tower and its resolved terminal disk supply all marked
meridians used in the two braid movies. -/
theorem common_fusion_of_edge_tubes (approx : EdgeTubeApproximation) (b : KnotBraid)
    (hs : b.toPL.SmoothlySlice) : ∃ j, Fusion (.braid b) j ∧ Fusion .unknot j :=
  common_fusion_of_edges_and_disks (segments_of_edge_tubes approx)
    (Meridian.meridians_of_closed_disks DiskTower.closed_meridian_disks) b hs

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
