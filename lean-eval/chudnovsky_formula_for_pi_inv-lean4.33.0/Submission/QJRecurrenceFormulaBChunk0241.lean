import Submission.QJRecurrenceFormulaBChunk0141

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceB_chunk_spec_02 :
    (listChunks128 jRecurrenceBFormula)[2]! =
      (listChunks128 jRecurrenceB)[2]! := by
  decide

end Submission.Helpers
