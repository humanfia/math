import Submission.QJRecurrenceFormulaAChunk1141

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_12 :
    (listChunks128 jRecurrenceAFormula)[12]! =
      (listChunks128 jRecurrenceA)[12]! := by
  decide

end Submission.Helpers
