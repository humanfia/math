import Submission.E8OrbitCertificateClosedRow16

namespace Submission.E8OrbitCertificateClosedRow24

open Submission.E8OrbitData
open Submission.E8OrbitCertificateClosedBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem closed_range : closedRange 42672 44450 = true := by
  rfl

end Submission.E8OrbitCertificateClosedRow24
