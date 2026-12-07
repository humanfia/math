import Submission.E8OrbitData

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem orbit_map_size : orbitMap.size = 56881 := by
  rfl

end Submission.E8OrbitCertificate
