import Submission.TensorRecurrenceData

namespace Submission.RecurrenceRowProbe

open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem positiveRootArray_nodup :
    positiveRootArray.toList.Nodup := by
  decide

theorem positiveRootArray_toFinset :
    positiveRootArray.toList.toFinset =
      HighestWeightData.positiveRoots := by
  decide

example :
    recurrenceCoefficientRow 0 = recurrenceCoefficientMatrix[0]! := by
  of_decide_eq_true
  with_unfolding_all rfl

end Submission.RecurrenceRowProbe
