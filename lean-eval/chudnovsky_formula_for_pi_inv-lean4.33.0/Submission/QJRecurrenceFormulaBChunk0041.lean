import Submission.QJRecurrenceFormulaA41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option maxHeartbeats 0

theorem jRecurrenceB_chunk_spec_00 :
    (listChunks128 jRecurrenceBFormula)[0]! =
      (listChunks128 jRecurrenceB)[0]! := by
  decide

end Submission.Helpers
