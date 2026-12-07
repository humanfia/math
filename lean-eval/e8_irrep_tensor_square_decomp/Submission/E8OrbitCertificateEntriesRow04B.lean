import Submission.E8OrbitCertificateEntriesBase

namespace Submission.E8OrbitCertificateEntriesRow04B

open Submission.E8OrbitCertificateEntriesBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem entries_range : entriesRange 16002 17780 = true := by
  rfl

end Submission.E8OrbitCertificateEntriesRow04B
