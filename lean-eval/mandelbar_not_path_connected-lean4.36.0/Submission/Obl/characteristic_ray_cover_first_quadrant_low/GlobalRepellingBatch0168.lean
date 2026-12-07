import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingData0168

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling1349 : IntegerParameterRepelling ⟨125000000000, 125000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨125000000000, 125000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1349)

theorem globalRepelling1350 : IntegerParameterRepelling ⟨62500000000, 312500000000, 90156114605⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨62500000000, 312500000000, 90156114605⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1350)

theorem globalRepelling1351 : IntegerParameterRepelling ⟨62500000000, 437500000000, 90156114605⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨62500000000, 437500000000, 90156114605⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling1351)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
