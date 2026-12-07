import Submission.TensorRecurrenceData

namespace Submission.EnumerationProbe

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

end Submission.EnumerationProbe
