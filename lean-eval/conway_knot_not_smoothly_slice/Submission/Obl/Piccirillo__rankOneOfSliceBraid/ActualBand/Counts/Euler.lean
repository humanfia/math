-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/Euler.lean.
-- Adapted from o108/x0243, Euler.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.Axis
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.HandleCount

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Submission.Lib.BandedUnlink

/-- Deleting the interiors of the bands of a marked planar ribbon produces
one disk for each zero handle. Count on the domain, where ribbon piercings
in the spatial image do not identify different points. -/
theorem presentation_handle_count {d : ℕ} (B : Presentation d) :
    B.bands + 1 = B.disks + d := by
  have h := winding_count_handles B
  rw [winding_rank_domain] at h
  omega

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
