import Submission.E8OrbitCertificateSumRow02

namespace Submission.E8OrbitCertificateSumRow10

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 40960 4096 = 38191 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow10
