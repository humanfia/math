import Submission.E8OrbitCertificateSumRow04

namespace Submission.E8OrbitCertificateSumRow12

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 49152 4096 = 35653 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow12
