import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SupportedTrace
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.EdgeTubeRanks

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

/-- Polygonalizing one parametrized diameter by a source homeomorphism
supported inside its ball suffices for all the edge replacements. -/
theorem edge_tubes_of_axis (axis : Axis.PolygonalizesAxis) : EdgeTubeApproximation := by
  intro a b h r s ε hr hab hs _ hε caps
  exact Axis.approximation_of_polygonalization axis a b h r s ε hr hab hs hε caps

theorem rankOne_of_axis_and_triangle (axis : Axis.PolygonalizesAxis)
    (triangle : Cells.FullBoundaryStraightening 3) (b : Submission.Lib.BraidLee.KnotBraid)
    (hs : b.toPL.SmoothlySlice) : Submission.Lib.BraidLee.rankAtOne b = 1 :=
  rankOne_of_tube_and_triangle (edge_tubes_of_axis axis) triangle b hs

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
