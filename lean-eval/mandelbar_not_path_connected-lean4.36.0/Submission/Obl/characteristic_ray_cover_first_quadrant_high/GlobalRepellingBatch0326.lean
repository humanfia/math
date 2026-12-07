import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.GlobalRepellingData0326

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling2608 : IntegerParameterRepelling ⟨1031250000000, 1656250000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1031250000000, 1656250000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2608)

theorem globalRepelling2609 : IntegerParameterRepelling ⟨1031250000000, 1718750000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1031250000000, 1718750000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2609)

theorem globalRepelling2610 : IntegerParameterRepelling ⟨1093750000000, 1656250000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1093750000000, 1656250000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2610)

theorem globalRepelling2611 : IntegerParameterRepelling ⟨1093750000000, 1718750000000, 45078057304⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1093750000000, 1718750000000, 45078057304⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2611)

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
