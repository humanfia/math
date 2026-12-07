import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit11

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 45056 11825 =
      packedSumRange 45056 4096 + packedSumRange 49152 7729 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    45056 4096 7729 11825 49152 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit11
