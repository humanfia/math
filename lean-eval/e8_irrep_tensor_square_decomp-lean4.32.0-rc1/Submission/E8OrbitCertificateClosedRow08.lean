import Submission.E8OrbitCertificateClosedRow00

namespace Submission.E8OrbitCertificateClosedRow08

open Submission.E8OrbitData
open Submission.E8OrbitCertificateClosedBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem closed_range : closedRange 14224 16002 = true := by
  rfl

end Submission.E8OrbitCertificateClosedRow08
