import Submission.E8OrbitCertificateSumRow05

namespace Submission.E8OrbitCertificateSumRow13

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 53248 3633 = 24120 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow13
