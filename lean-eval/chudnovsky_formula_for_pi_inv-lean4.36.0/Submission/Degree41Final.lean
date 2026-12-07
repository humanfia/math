import Submission.Degree41OrbitLimit

set_option warningAsError false

noncomputable section

open Complex Filter Function UpperHalfPlane
open scoped Topology

namespace Degree41Analytic

theorem phi41Value_weber_degree41 (z : ℍ) :
    phi41Value (WeberSystemCertificate.weberF z)
      (WeberSystemCertificate.weberF (divide41Point z)) = 0 :=
  phi41Value_weber_degree41_of_finite_limits
    (fun j hj ↦ orbitNorm_tendsto_zero j hj) z

theorem p41Value_weber_degree41 (z : ℍ) :
    p41Value (WeberSystemCertificate.weberF z ^ 2)
      (WeberSystemCertificate.weberF (divide41Point z) ^ 2) = 0 :=
  p41Value_weber_degree41_of_finite_limits
    (fun j hj ↦ orbitNorm_tendsto_zero j hj) z

end Degree41Analytic
