import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit12

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 49152 7729 =
      packedSumRange 49152 4096 + packedSumRange 53248 3633 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    49152 4096 3633 7729 53248 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit12
