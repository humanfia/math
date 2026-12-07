import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DirectPolygonPair
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

open Set LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The two remaining geometric inputs have the frozen statements of o149
and o156. The marked polygon, displacement and ambient realization are
provided by already established results. -/
theorem finitePL_of_segment_and_meridian (edge : MoveGraph.SegmentStraightening)
    (fill : DiskSweep.MeridianFilling) (P Q : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3)
    (hp : P.IsSimple) (hq : Q.IsSimple) (compact : IsCompact K)
    (fix : EqOn h id Kᶜ) (map : h '' P.image = Q.image) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' P.image = Q.image :=
  MoveGraph.finitePL_of_edges_and_meridians Submission.Piccirillo.plNearCoreOfMarkedTetrahedronPair
    edge fill P Q h K hp hq compact fix map

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
