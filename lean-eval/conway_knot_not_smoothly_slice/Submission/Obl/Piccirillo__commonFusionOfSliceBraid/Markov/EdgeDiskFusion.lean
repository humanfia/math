import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.MeridianFusion
import Submission.Obl.Piccirillo__markovChainOfOrientedTriangleMoves
import Submission.Obl.Piccirillo__matchProductTubesLocally

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Lib.RibbonPresentation Lib.BraidLee

/-- Straightening the edges and filling the marked meridian disks suffices for
the two fusion presentations. The tube and triangle-move comparisons use the
unconditional models. -/
theorem common_fusion_of_edges_and_disks (edges : SegmentStraightening) (disks : MeridianDisks)
    (b : KnotBraid) (slice : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j :=
  common_fusion_of_meridians Piccirillo.matchProductTubesLocally
    edges disks Piccirillo.markovChainOfOrientedTriangleMoves b slice

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
