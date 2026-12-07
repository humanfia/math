import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_lower_half.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingData0168

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling1344 : IntegerParameterRepelling ⟨1187500000000, -1562500000000, 90156114605⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1187500000000, -1562500000000, 90156114605⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1344)

theorem globalRepelling1345 : IntegerParameterRepelling ⟨1375000000000, -1625000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1375000000000, -1625000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1345)

theorem globalRepelling1346 : IntegerParameterRepelling ⟨1125000000000, -1375000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1125000000000, -1375000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1346)

theorem globalRepelling1347 : IntegerParameterRepelling ⟨1125000000000, -1125000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1125000000000, -1125000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1347)

theorem globalRepelling1348 : IntegerParameterRepelling ⟨1125000000000, -875000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1125000000000, -875000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1348)

end Submission.Obl.characteristic_ray_cover_lower_half
