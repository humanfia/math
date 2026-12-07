import Submission.QJRecurrenceFormulaABase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceA_chunk_spec_00 :
    (listChunks128 jRecurrenceAFormula)[0]! =
      (listChunks128 jRecurrenceA)[0]! := by
  decide

end Submission.Helpers
