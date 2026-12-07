import Submission.E8OrbitCertificateSumRow00

namespace Submission.E8OrbitCertificateSumRow08

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 32768 4096 = 50575 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow08
