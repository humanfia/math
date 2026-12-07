import Submission.QJRecurrenceFormulaBChunk0041

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceB_chunk_spec_01 :
    (listChunks128 jRecurrenceBFormula)[1]! =
      (listChunks128 jRecurrenceB)[1]! := by
  decide

end Submission.Helpers
