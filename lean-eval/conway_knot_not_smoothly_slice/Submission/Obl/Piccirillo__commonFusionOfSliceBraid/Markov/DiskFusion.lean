import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.DiskComparison
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.CoreTubeComparison

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.RibbonPresentation Lib.BraidLee
open Lib.LocalTorusComparison (LocalTubeMatching)
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)

/-- A spanning PL disk for each marked triangle is enough for the full
polygonal link comparison. No extension of that disk across a three-cell is
part of the filling datum. -/
theorem polygon_pair_of_disk_filling (tubes : LocalTubeMatching) (segments : SegmentStraightening)
    (fill : RelativeDiskFilling) (L M : Set PLKnot) (h : R3 ≃ₜ R3) (K : Set R3)
    (hL : IsLink L) (hM : IsLink M) (hK : IsCompact K) (fix : EqOn h id Kᶜ)
    (carry : CarriesLink h L M) : PolygonalEquivalence L M := by
  obtain ⟨k,hk,reg,ck⟩ := affine_near_links_of_tube_matching tubes L M h K hL hM hK fix carry
  exact polygon_pair_of_graph_comparison segments (triangle_step_of_disk_filling fill) hL hM k hk reg ck

theorem common_fusion_of_disk_filling (tubes : LocalTubeMatching) (segments : SegmentStraightening)
    (fill : RelativeDiskFilling) (triangle : TriangleMarkov) (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j := by
  refine common_fusion_from_markov (markov_of_link_comparison ?_ triangle) b hs
  intro L M hL hM H c
  obtain ⟨h,K,hK,fix,onL⟩ := Piccirillo.localizeTopAmbientEndpoint H (carrier L) (carrier_isCompact hL.1)
  exact polygon_pair_of_disk_filling tubes segments fill L M h K hL hM hK fix (carries_of_eq_on_carrier c onL)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
