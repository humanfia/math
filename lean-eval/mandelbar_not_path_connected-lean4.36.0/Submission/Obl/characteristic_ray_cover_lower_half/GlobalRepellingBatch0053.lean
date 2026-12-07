import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_lower_half.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_lower_half.GlobalRepellingData0053

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.characteristic_ray_cover_lower_half

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling0424 : IntegerParameterRepelling ⟨-125000000000, -625000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨-125000000000, -625000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling0424)

theorem globalRepelling0425 : IntegerParameterRepelling ⟨-375000000000, -375000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨-375000000000, -375000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling0425)

theorem globalRepelling0426 : IntegerParameterRepelling ⟨-375000000000, -125000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨-375000000000, -125000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling0426)

theorem globalRepelling0427 : IntegerParameterRepelling ⟨-125000000000, -375000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨-125000000000, -375000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling0427)

theorem globalRepelling0428 : IntegerParameterRepelling ⟨-125000000000, -125000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨-125000000000, -125000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling0428)

end Submission.Obl.characteristic_ray_cover_lower_half
