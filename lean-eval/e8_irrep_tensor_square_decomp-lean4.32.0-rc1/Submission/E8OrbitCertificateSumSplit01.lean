import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit01

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 4096 52785 =
      packedSumRange 4096 4096 + packedSumRange 8192 48689 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    4096 4096 48689 52785 8192 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit01
