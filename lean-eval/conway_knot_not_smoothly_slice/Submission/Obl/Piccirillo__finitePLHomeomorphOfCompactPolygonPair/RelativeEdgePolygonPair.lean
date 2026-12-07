import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonViaSegment
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeSegmentApproximation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set LeanEval.KnotTheory

/-- Relative approximation on thin tubes about intervals gives the full
polygon-pair theorem. All disk, sphere and ambient realization inputs are
discharged. -/
theorem finitePL_of_edge_tube_approximation (approx : RelativeEdgeApproximation)
    (P Q : PLKnot) (h : R3 ≃ₜ R3) (K : Set R3) (hp : P.IsSimple) (hq : Q.IsSimple)
    (hc : IsCompact K) (fix : EqOn h id Kᶜ) (im : h '' P.image = Q.image) :
    ∃ g : R3 ≃ₜ R3, Submission.Lib.PolygonalMoves.FinitePL g ∧ g '' P.image = Q.image :=
  finitePL_of_relative_segments (segments_of_tube_approximation approx) P Q h K hp hq hc fix im

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
