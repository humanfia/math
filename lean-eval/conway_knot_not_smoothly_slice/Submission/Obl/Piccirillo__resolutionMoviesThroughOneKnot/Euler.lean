-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Euler.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Axis
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.HandleCount

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

open Submission.Lib.BandedUnlink

/-- Deleting the interiors of the bands of a marked planar ribbon produces
one disk for each zero handle. Count on the domain, where ribbon piercings
in the spatial image do not identify different points. -/
theorem presentation_handle_count {d : ℕ} (B : Presentation d) :
    B.bands + 1 = B.disks + d := by
  have h := winding_count_handles B
  rw [winding_rank_domain] at h
  omega

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot
