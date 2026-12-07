-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Polyline.lean.
import Mathlib
import ChallengeDeps

open Set LeanEval.KnotTheory
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

abbrev TraceFormulasOn (f : ℝ → R3) (D : Set ℝ) : Prop :=
  ∃ F : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ D, ∃ L ∈ F, f t = L t

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
