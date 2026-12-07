import Submission.QJRecurrenceFormulaAChunk0341

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_04 :
    (listChunks128 jRecurrenceAFormula)[4]! =
      (listChunks128 jRecurrenceA)[4]! := by
  decide

end Submission.Helpers
