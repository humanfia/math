import Submission.E8OrbitCertificateSumBase

namespace Submission.E8OrbitCertificateSumRow03

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 12288 4096 = 59679 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow03
