import Submission.E8OrbitCertificateSumRow01

namespace Submission.E8OrbitCertificateSumRow09

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 36864 4096 = 44336 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow09
