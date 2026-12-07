import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit08

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 32768 24113 =
      packedSumRange 32768 4096 + packedSumRange 36864 20017 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    32768 4096 20017 24113 36864 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit08
