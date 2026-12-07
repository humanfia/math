import Submission.QJRecurrenceFormulaAChunk0041

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_01 :
    (listChunks128 jRecurrenceAFormula)[1]! =
      (listChunks128 jRecurrenceA)[1]! := by
  decide

end Submission.Helpers
