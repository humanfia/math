import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit03

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 12288 44593 =
      packedSumRange 12288 4096 + packedSumRange 16384 40497 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    12288 4096 40497 44593 16384 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit03
