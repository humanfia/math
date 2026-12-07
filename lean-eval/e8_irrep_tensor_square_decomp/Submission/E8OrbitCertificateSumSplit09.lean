import Submission.E8OrbitCertificateSumSplitBase

namespace Submission.E8OrbitCertificateSumSplit09

open Submission.E8OrbitCertificateSumBase

theorem split :
    packedSumRange 36864 20017 =
      packedSumRange 36864 4096 + packedSumRange 40960 15921 := by
  exact E8OrbitCertificateSumSplitBase.packedSumRange_add_explicit
    36864 4096 15921 20017 40960 (by rfl) (by rfl)

end Submission.E8OrbitCertificateSumSplit09
