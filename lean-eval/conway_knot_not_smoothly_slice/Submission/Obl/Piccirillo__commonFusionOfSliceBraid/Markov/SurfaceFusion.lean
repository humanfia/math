import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.FusionComparison
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SurfaceLinkPair
import Submission.Obl.Piccirillo__localizeTopAmbientEndpoint

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.RibbonPresentation Lib.BraidLee
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)
open Lib.LocalTorusComparison (LocalTubeMatching)

/-- Relative segment, triangle and marked tube comparison suffice for the
spatial part of the oriented Markov problem. -/
theorem markov_of_surface_straightening (tubes : LocalTubeMatching) (segments : SegmentStraightening)
    (faces : TriangleStraightening) (triangle : TriangleMarkov) (a z : Diagram)
    (ha : a.Valid) (hz : z.Valid) (iso : Isotopic a z) : Movie a z 0 := by
  refine markov_of_link_comparison ?_ triangle a z ha hz iso
  intro L M hL hM H c
  obtain ⟨h,K,hK,fix,onL⟩ := Piccirillo.localizeTopAmbientEndpoint H (carrier L) (carrier_isCompact hL.1)
  exact polygon_pair_of_surface_straightening tubes segments faces L M h K hL hM hK fix (carries_of_eq_on_carrier c onL)

theorem common_fusion_of_surface_straightening (tubes : LocalTubeMatching) (segments : SegmentStraightening)
    (faces : TriangleStraightening) (triangle : TriangleMarkov) (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j :=
  common_fusion_from_markov (markov_of_surface_straightening tubes segments faces triangle) b hs

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
