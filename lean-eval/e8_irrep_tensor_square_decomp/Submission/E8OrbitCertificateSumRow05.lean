import Submission.E8OrbitCertificateSumBase

namespace Submission.E8OrbitCertificateSumRow05

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 20480 4096 = 60540 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow05
