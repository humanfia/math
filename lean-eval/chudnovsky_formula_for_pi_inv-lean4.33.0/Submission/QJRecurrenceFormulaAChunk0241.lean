import Submission.QJRecurrenceFormulaAChunk0141

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_02 :
    (listChunks128 jRecurrenceAFormula)[2]! =
      (listChunks128 jRecurrenceA)[2]! := by
  decide

end Submission.Helpers
