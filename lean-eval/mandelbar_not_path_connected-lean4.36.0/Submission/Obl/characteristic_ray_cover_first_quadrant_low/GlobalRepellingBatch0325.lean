import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.FastRepellingSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.IntegerCertificateDataSound
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.GlobalRepellingData0325

open Submission.Obl.attachment_periodic_access_height
open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem globalRepelling2605 : IntegerParameterRepelling ⟨1125000000000, 875000000000, 180312229206⟩ := by
  exact IntegerCertificateData.RepellingCertificate.sound
    (P := ⟨1125000000000, 875000000000, 180312229206⟩) (FastRepelling.repelling_of_checked IntegerCertificateData.globalRepelling2605)

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
