import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalRepellingData0256

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling2048 : IntegerParameterRepelling ⟨453857421875, 1148681640625, 352172326⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453857421875, 1148681640625, 352172326⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2048)

theorem globalRepelling2049 : IntegerParameterRepelling ⟨453857421875, 1149169921875, 352172326⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453857421875, 1149169921875, 352172326⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2049)

theorem globalRepelling2050 : IntegerParameterRepelling ⟨453247070312, 1149536132812, 176086165⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453247070312, 1149536132812, 176086165⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2050)

theorem globalRepelling2051 : IntegerParameterRepelling ⟨453247070312, 1149780273438, 176086165⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453247070312, 1149780273438, 176086165⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2051)

theorem globalRepelling2052 : IntegerParameterRepelling ⟨453491210938, 1149536132812, 176086165⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453491210938, 1149536132812, 176086165⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2052)

theorem globalRepelling2053 : IntegerParameterRepelling ⟨453491210938, 1149780273438, 176086165⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453491210938, 1149780273438, 176086165⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2053)

theorem globalRepelling2054 : IntegerParameterRepelling ⟨453735351562, 1149536132812, 176086165⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453735351562, 1149536132812, 176086165⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2054)

theorem globalRepelling2055 : IntegerParameterRepelling ⟨453735351562, 1149780273438, 176086165⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨453735351562, 1149780273438, 176086165⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2055)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
