import Submission.QFinalGroupedBatch01Code07

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds01_08_eq :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      1 phi41GroupedPowerSeeds01
        phi41GroupedExpandedPowerSeeds01 8
    codes.1 = codes.2 := by
  decide

end Submission.Helpers
