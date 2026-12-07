import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalRepellingData0231

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling1852 : IntegerParameterRepelling ⟨218750000000, 1031250000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨218750000000, 1031250000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1852)

theorem globalRepelling1853 : IntegerParameterRepelling ⟨281250000000, 1031250000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨281250000000, 1031250000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1853)

theorem globalRepelling1854 : IntegerParameterRepelling ⟨281250000000, 1093750000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨281250000000, 1093750000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1854)

theorem globalRepelling1855 : IntegerParameterRepelling ⟨328125000000, 1015625000000, 22539028654⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨328125000000, 1015625000000, 22539028654⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1855)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
