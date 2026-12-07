import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit04

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 16384 40497 =
      packedSumRange 16384 4096 + packedSumRange 20480 36401 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    16384 4096 36401 40497 20480 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit04
