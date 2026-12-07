import Submission.QJRecurrenceFormulaAChunk0441

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_05 :
    (listChunks128 jRecurrenceAFormula)[5]! =
      (listChunks128 jRecurrenceA)[5]! := by
  decide

end Submission.Helpers
