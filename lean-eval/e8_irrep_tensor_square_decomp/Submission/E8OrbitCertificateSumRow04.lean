import Submission.E8OrbitCertificateSumBase

namespace Submission.E8OrbitCertificateSumRow04

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 16384 4096 = 61756 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow04
