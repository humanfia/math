import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Arcs.ChartedTree
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.AxisRanks
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk

theorem Submission.Piccirillo.rankOneOfSliceBraid :
    ∀ b : Submission.Lib.BraidLee.KnotBraid,
      LeanEval.KnotTheory.PLKnot.SmoothlySlice b.toPL → Submission.Lib.BraidLee.rankAtOne b = 1 :=
  Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.rankOne_of_axis_and_triangle
    Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.ArcDissection.polygonalizes_supported_axis
    Submission.Obl.Piccirillo__rankOneOfSliceBraid.TriangleDisk.straighten
