import Submission.E8OrbitCertificateSumBase

namespace Submission.E8OrbitCertificateSumSplitBase

open Submission.E8OrbitCertificateSumBase

theorem packedSumRange_add_explicit
    (start a b total next : Nat)
    (htotal : total = a + b) (hnext : next = start + a) :
    packedSumRange start total =
      packedSumRange start a + packedSumRange next b := by
  subst total
  subst next
  exact packedSumRange_add start a b

end Submission.E8OrbitCertificateSumSplitBase
