import Submission.E8OrbitCertificateClosedRow01

namespace Submission.E8OrbitCertificateClosedRow09

open Submission.E8OrbitData
open Submission.E8OrbitCertificateClosedBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem closed_range : closedRange 16002 17780 = true := by
  rfl

end Submission.E8OrbitCertificateClosedRow09
