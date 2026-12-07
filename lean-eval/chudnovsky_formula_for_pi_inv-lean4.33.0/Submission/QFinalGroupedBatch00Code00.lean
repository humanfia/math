import Submission.QFinalGroupedBatch00Expanded
import Submission.QFinalGroupedBatchCertificateBase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds00_00_eq :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      0 phi41GroupedPowerSeeds00
        phi41GroupedExpandedPowerSeeds00 0
    codes.1 = codes.2 := by
  decide

end Submission.Helpers
