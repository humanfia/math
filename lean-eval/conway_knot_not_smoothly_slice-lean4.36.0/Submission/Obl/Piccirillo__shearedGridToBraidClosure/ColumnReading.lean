-- Adapted from o134, session x0290, e963bbf, ColumnReading.lean.
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnReadingData

import Submission.Obl.Piccirillo__shearedGridToBraidClosure.GroupedRows

namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnReading

open IntegerTracks LinearMovie

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private theorem all_rows :
    rows directions samples.length (spans samples) = true := by
  apply GroupedRows.checked_rows_of_chunks _ _ _ (by simp [spans]) 4 142
  decide +kernel

local instance : NeZero samples.length := ⟨by decide +kernel⟩

theorem verified : Certificate vertices := by
  apply certificate samples srcScale dstScale (by decide +kernel) (by decide +kernel) (by decide +kernel) directions
  · decide +kernel
  · exact all_rows

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.ColumnReading
