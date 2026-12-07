import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit06

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 24576 32305 =
      packedSumRange 24576 4096 + packedSumRange 28672 28209 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    24576 4096 28209 32305 28672 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit06
