import Submission.E8OrbitCertificateSumBase

namespace Submission.E8OrbitCertificateSumRow02

open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem packed_sum : packedSumRange 8192 4096 = 71876 := by
  unfold packedSumRange packedMultiplicityAt
  rfl

end Submission.E8OrbitCertificateSumRow02
