import Mathlib
import ChallengeDeps
import Submission.Lib.PolygonalMoves
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativeEdgePolygonPair
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ApproximateEdge

theorem Submission.Piccirillo.finitePLHomeomorphOfCompactPolygonPair : ∀ (P Q : LeanEval.KnotTheory.PLKnot) (h : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3) (K : Set LeanEval.KnotTheory.R3), P.IsSimple → Q.IsSimple → IsCompact K → Set.EqOn h id Kᶜ → h '' P.image = Q.image → ∃ g : LeanEval.KnotTheory.R3 ≃ₜ LeanEval.KnotTheory.R3, Submission.Lib.PolygonalMoves.FinitePL g ∧ g '' P.image = Q.image := by
  refine Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.finitePL_of_edge_tube_approximation ?_
  intro a b h r s ε hr hab hs _ hε caps
  exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.approximation_of_polygonalization
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.polygonalizes_axis
    a b h r s ε hr hab hs hε caps
