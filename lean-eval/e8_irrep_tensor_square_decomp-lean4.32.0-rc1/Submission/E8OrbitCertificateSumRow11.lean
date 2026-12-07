import Submission.E8OrbitCertificateSumRow03

namespace Submission.E8OrbitCertificateSumRow11

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 45056 4096 = 38180 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow11
