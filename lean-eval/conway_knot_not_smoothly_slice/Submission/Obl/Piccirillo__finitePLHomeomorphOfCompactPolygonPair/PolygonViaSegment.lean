import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ExactMeridianFilling
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeMeridianReduction

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves

/-- Straightening one segment relative to its endpoint germs suffices for
the finite PL equivalence of compactly supported polygon pairs. -/
theorem finitePL_of_relative_segments (edge : MoveGraph.SegmentStraightening)
    (P Q : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3) (hp : P.IsSimple) (hq : Q.IsSimple)
    (hc : IsCompact K) (fix : EqOn h id Kᶜ) (im : h '' P.image = Q.image) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' P.image = Q.image :=
  finitePL_of_segment_and_meridian edge exact_meridian_filling P Q h K hp hq hc fix im

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
