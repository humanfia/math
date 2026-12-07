-- Adapted from o134, session x0290, e963bbf, ColumnSpread.lean.
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnSpreadData

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnSpread

open IntegerTracks LinearMovie

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private abbrev es := spans samples

private theorem row0 : rows directions 112 (es.drop 0) = true := by decide +kernel

local instance : NeZero samples.length := ⟨by decide +kernel⟩

theorem verified : Certificate vertices := by
  apply certificate samples srcScale dstScale (by decide +kernel) (by decide +kernel) (by decide +kernel) directions
  · decide +kernel
  · rw [show samples.length = 112 from by decide +kernel]
    simpa only [List.drop_zero] using row0

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnSpread
