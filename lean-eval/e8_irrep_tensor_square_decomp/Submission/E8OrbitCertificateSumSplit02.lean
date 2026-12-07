import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit02

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 8192 48689 =
      packedSumRange 8192 4096 + packedSumRange 12288 44593 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    8192 4096 44593 48689 12288 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit02
