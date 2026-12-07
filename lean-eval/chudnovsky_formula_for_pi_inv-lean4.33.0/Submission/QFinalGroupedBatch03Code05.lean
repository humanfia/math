import Submission.QFinalGroupedBatch03Code04

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds03_05_eq :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      3 phi41GroupedPowerSeeds03
        phi41GroupedExpandedPowerSeeds03 5
    codes.1 = codes.2 := by
  decide

end Submission.Helpers
