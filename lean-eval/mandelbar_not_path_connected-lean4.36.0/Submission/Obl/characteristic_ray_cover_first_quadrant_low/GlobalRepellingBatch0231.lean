import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingData0231

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling1848 : IntegerParameterRepelling ⟨687500000000, 812500000000, 90156114605⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨687500000000, 812500000000, 90156114605⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1848)

theorem globalRepelling1849 : IntegerParameterRepelling ⟨687500000000, 937500000000, 90156114605⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨687500000000, 937500000000, 90156114605⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1849)

theorem globalRepelling1850 : IntegerParameterRepelling ⟨875000000000, 625000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨875000000000, 625000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1850)

theorem globalRepelling1851 : IntegerParameterRepelling ⟨875000000000, 875000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨875000000000, 875000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1851)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
