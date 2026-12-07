import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingArith
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepellingInit

/-! The fast checker certifies `RepellingCertificate`: the list bookkeeping of
`FastRepellingLists`, the arithmetic of `FastRepellingArith` and the initial rows of
`FastRepellingInit`. -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling

open IntegerCertificateData

/-- **Soundness of the fast repelling checker.** -/
theorem repelling_of_caseB {P : IntegerRayDisk} (c : FastCase) (h : caseB P c = true) :
    RepellingCertificate P :=
  repelling_of_caseB_of cellB_sound insideCell_sound sphereCellB_sound initRows_disks
    initRows_ends c h

/-- **Soundness of a checked fast certificate.** -/
theorem repelling_of_checked {P : IntegerRayDisk} (h : Checked P) : RepellingCertificate P :=
  repelling_of_checked_of cellB_sound insideCell_sound sphereCellB_sound initRows_disks
    initRows_ends h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
