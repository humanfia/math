import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Markov
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells.RelativeFaces

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

namespace Cells

/-- PL approximation in the complement of a marking needs only the relative edge and
triangle replacements once the ball bounded by a polyhedral sphere can be filled. -/
theorem open_approximation_of_relative_faces (edge : RelativeEdges) (triangle : FullBoundaryStraightening 3) :
    OpenApproximation :=
  approximation_of_critical_attachments (straighten_mesh_edge edge) triangle
    Submission.Piccirillo.plBallOfPolyhedralBoundaryImage

end Cells

/-- Relative PL replacements of segments and triangular faces suffice to determine
the filtration-one rank of every smoothly slice braid. -/
theorem rankOne_of_relative_faces (edge : Cells.RelativeEdges)
    (triangle : Cells.FullBoundaryStraightening 3) (b : Submission.Lib.BraidLee.KnotBraid)
    (hs : b.toPL.SmoothlySlice) : Submission.Lib.BraidLee.rankAtOne b = 1 :=
  rankOne_of_open_approximation (Cells.open_approximation_of_relative_faces edge triangle) b hs

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
