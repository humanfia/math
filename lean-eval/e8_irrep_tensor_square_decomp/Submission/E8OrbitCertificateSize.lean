import Submission.E8OrbitData

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem orbit_seed_packed_size : orbitSeedPacked.size = 7 := by
  rfl

theorem orbit_packed_size : orbitPacked.size = 56881 := by
  simp [orbitPacked]

theorem orbit_tail_packed_size : orbitTailPacked.size = 56874 := by
  simp [orbitTailPacked]

theorem orbit_nodes_size : orbitNodes.size = 56881 := by
  rw [orbitNodes, Array.size_map]
  exact orbit_packed_size

theorem orbit_head : orbitState.head = 56881 := by
  change orbitNodes.size = 56881
  exact orbit_nodes_size

end Submission.E8OrbitCertificate
