import Submission.E8OrbitCertificateEntriesBase

namespace Submission.E8OrbitCertificateEntriesRow02

open Submission.E8OrbitCertificateEntriesBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem entries_range : entriesRange 7112 10668 = true := by
  rfl

end Submission.E8OrbitCertificateEntriesRow02
