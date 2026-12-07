import Submission.E8OrbitCertificateClosedBase

namespace Submission.E8OrbitCertificateClosedRow03

open Submission.E8OrbitData
open Submission.E8OrbitCertificateClosedBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem closed_range : closedRange 5334 7112 = true := by
  rfl

end Submission.E8OrbitCertificateClosedRow03
