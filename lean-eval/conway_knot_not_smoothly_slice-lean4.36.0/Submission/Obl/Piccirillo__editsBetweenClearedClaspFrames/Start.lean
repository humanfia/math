import Submission.Lib.AnnularClaspData.Stage
import Submission.Lib.KirbyEarChecks

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem frame_zero_valid : (frame 0).Valid :=
  ⟨Submission.Lib.KirbyEarChecks.SegmentCheck.simple_sound (by decide +kernel), Submission.Lib.KirbyEarChecks.SegmentCheck.simple_sound (by decide +kernel),
   Submission.Lib.KirbyEarChecks.SegmentCheck.simple_sound (by decide +kernel), loci_disjoint (by decide +kernel),
   loci_disjoint (by decide +kernel), loci_disjoint (by decide +kernel)⟩

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
