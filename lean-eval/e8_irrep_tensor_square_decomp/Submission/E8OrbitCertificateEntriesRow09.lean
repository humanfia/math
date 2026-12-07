import Submission.E8OrbitCertificateEntriesRow01

namespace Submission.E8OrbitCertificateEntriesRow09

open Submission.E8OrbitCertificateEntriesBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem entries_range : entriesRange 32004 35560 = true := by
  rfl

end Submission.E8OrbitCertificateEntriesRow09
