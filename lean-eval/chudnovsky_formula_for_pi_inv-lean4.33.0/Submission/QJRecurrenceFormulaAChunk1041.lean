import Submission.QJRecurrenceFormulaAChunk0941

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_10 :
    (listChunks128 jRecurrenceAFormula)[10]! =
      (listChunks128 jRecurrenceA)[10]! := by
  decide

end Submission.Helpers
