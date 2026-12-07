import Submission.QJRecurrenceFormulaAChunk0241

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_03 :
    (listChunks128 jRecurrenceAFormula)[3]! =
      (listChunks128 jRecurrenceA)[3]! := by
  decide

end Submission.Helpers
