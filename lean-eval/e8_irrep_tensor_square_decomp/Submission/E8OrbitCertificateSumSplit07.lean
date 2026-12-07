import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit07

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 28672 28209 =
      packedSumRange 28672 4096 + packedSumRange 32768 24113 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    28672 4096 24113 28209 32768 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit07
