import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit05

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 20480 36401 =
      packedSumRange 20480 4096 + packedSumRange 24576 32305 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    20480 4096 32305 36401 24576 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit05
