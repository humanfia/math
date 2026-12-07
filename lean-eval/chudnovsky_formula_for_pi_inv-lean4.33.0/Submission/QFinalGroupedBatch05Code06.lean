import Submission.QFinalGroupedBatch05Code05

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

theorem phi41GroupedPrincipalCodesFromSeeds05_06_eq :
    let codes := phi41GroupedPrincipalCodesFromSeedsAt
      5 phi41GroupedPowerSeeds05
        phi41GroupedExpandedPowerSeeds05 6
    codes.1 = codes.2 := by
  decide

end Submission.Helpers
