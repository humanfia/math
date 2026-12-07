import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

namespace Geometry.Equichordal

open Set Metric

/-- Principal endpoint pairs represented by the horizontal closure of actual
length-n histories on the original common fan disk. -/
def boundaryHorizontalEndpointMatches {cfg : GeneralizedConfig}
    (D : BoundaryFanData cfg) (n : ℕ) :
    Set (ball (0 : ℂ) D.r × ball (0 : ℂ) D.r) :=
  {w | ∃ H : BoundaryAnchoredHistory D n,
    H ∈ closure {K : BoundaryAnchoredHistory D n | K.IsOrdinary} ∧
    anchoredHistoryParameter H = w.2 ∧
    anchoredHistoryPhase H 0 = affineToCP2 (-D.B.Φs w.1.val)}

end Geometry.Equichordal
