import Submission.QFinalGroupedBatch02Code08

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds02_09_eq :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      2 phi41GroupedPowerSeeds02
        phi41GroupedExpandedPowerSeeds02 9
    codes.1 = codes.2 := by
  decide

end Submission.Helpers
