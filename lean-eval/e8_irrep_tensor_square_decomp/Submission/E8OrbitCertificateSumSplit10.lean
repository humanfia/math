import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit10

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 40960 15921 =
      packedSumRange 40960 4096 + packedSumRange 45056 11825 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    40960 4096 11825 15921 45056 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit10
