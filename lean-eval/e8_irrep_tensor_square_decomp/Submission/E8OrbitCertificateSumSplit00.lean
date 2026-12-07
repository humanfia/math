import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit00

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 0 56881 =
      packedSumRange 0 4096 + packedSumRange 4096 52785 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    0 4096 52785 56881 4096 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit00
