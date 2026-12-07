-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FixedAxis.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PartialTrace

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.TorusRegions
open scoped Topology

/-- Compactly supported transverse regularization of a chart that fixes the
diameter pointwise and equals the identity in neighborhoods of its poles. -/
theorem prepare_fixed_axis
    (products : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (h : R3 ≃ₜ R3) (fix : EqOn h id openAxis)
    (poles : ∀ x ∈ closedAxis, x ∉ ball 0 1 → ⇑h =ᶠ[𝓝 x] id) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball 0 1) ∧
      ∀ x ∈ openAxis, SmoothNear (u.trans h).toOpenPartialHomeomorph x :=
  prepare_smooth_trace products h (OpenPartialHomeomorph.refl R3) (subset_univ _)
    contDiffOn_id contDiffOn_id fix poles

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
