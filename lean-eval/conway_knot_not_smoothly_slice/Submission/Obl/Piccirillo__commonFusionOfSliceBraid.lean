import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.EdgeSurface.Fusion
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.SurfacePolygonalization

/-- Cutting the slice disk gives a marked spatial presentation. Switching the
selected bands joins the split source and the unlink to the same oriented circuit. -/
theorem Submission.Piccirillo.commonFusionOfSliceBraid : ∀ b : Submission.Lib.BraidLee.KnotBraid, LeanEval.KnotTheory.PLKnot.SmoothlySlice (Submission.Lib.BraidLee.KnotBraid.toPL b) → ∃ j : Submission.Lib.BraidLee.KnotBraid, Submission.Lib.RibbonPresentation.Fusion (Submission.Lib.RibbonPresentation.KnotEnd.braid b) j ∧ Submission.Lib.RibbonPresentation.Fusion Submission.Lib.RibbonPresentation.KnotEnd.unknot j := by
  apply Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.common_fusion_of_edge_tubes
  intro a b h r s ε hr hab hs _ hε caps
  exact Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.approximation_of_polygonalization
    Submission.Obl.Piccirillo__commonFusionOfSliceBraid.EdgeTube.polygonalize_diameter a b h r s ε hr hab hs hε caps
