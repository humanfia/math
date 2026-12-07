-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/TraceReduction.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.NormalizedTrace
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.RoundRecognition

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori
open scoped Topology

/-- The precise original approximation conclusion, conditional only on the
ambient realization of the parametrized trace relative to the two poles. -/
theorem approximation_of_marked_traces (traces : RealizesDiameterTraces)
    (a b : R3) (h : R3 ≃ₜ R3) (r s ε : ℝ) (hr : 0 < r) (hab : 4*r < dist a b)
    (hs : 0 < s) (hε : 0 < ε) (caps : FormulasOn h (ball a (2*r) ∪ ball b (2*r))) :
    ∃ p : R3 → R3, ContinuousOn p (cthickening s (segment ℝ a b)) ∧
      InjOn p (cthickening s (segment ℝ a b)) ∧
      EqOn p h (cthickening s (segment ℝ a b) ∩ (ball a r ∪ ball b r)) ∧
      (∀ x ∈ cthickening s (segment ℝ a b), dist (h.symm (p x)) x < ε) ∧
      ∃ w, 0 < w ∧ w ≤ s ∧ FormulasOn p (cthickening w (segment ℝ a b)) :=
  approximation_of_diameter_straightening (straightens_of_traces
    (product_of_same_core TorusCurves.straighten_lifted_longitude compact_logspace_endpoint) traces)
    a b h r s ε hr hab hs hε caps

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
