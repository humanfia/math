import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_lower_half.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingData0137

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling1101 : IntegerParameterRepelling ⟨375000000000, -1625000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨375000000000, -1625000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1101)

theorem globalRepelling1102 : IntegerParameterRepelling ⟨125000000000, -1375000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨125000000000, -1375000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1102)

theorem globalRepelling1103 : IntegerParameterRepelling ⟨125000000000, -1125000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨125000000000, -1125000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1103)

end Submission.Obl.characteristic_ray_cover_lower_half
