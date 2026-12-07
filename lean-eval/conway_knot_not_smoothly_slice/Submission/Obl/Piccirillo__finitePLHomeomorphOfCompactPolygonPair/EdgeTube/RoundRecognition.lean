-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RoundRecognition.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.RoundGerm
import Submission.Obl.Piccirillo__matchCollaredSolidTori

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set LeanEval.KnotTheory
open Submission.Lib.MarkedHandles (redCircle)
open Submission.Obl.Piccirillo__matchCollaredSolidTori
open scoped ContDiff

/-- A local topological chart preserving the round circle has a smooth
representative near that circle after a compactly supported target change. -/
theorem regularize_round_germ (j : OpenPartialHomeomorph R3 R3) (dom : redCircle ⊆ j.source)
    (mark : j '' redCircle = redCircle) {W : Set R3} (oW : IsOpen W) (inW : redCircle ⊆ W) :
    ∃ (T : R3 ≃ₜ R3) (q : OpenPartialHomeomorph R3 R3), SupportedIn T W ∧
      redCircle ⊆ q.source ∧ q.source ⊆ j.source ∧ q '' redCircle = redCircle ∧
      ContDiffOn ℝ ∞ q q.source ∧ ContDiffOn ℝ ∞ q.symm q.target ∧ EqOn (T ∘ j) q q.source :=
  round_germ_of_products (product_of_same_core TorusCurves.straighten_lifted_longitude
    compact_logspace_endpoint) j dom mark oW inW

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
