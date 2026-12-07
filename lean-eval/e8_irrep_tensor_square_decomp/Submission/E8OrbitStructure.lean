import Submission.E8OrbitCertificate

namespace Submission.E8OrbitStructure

open Submission.E8OrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem seed_present (s : Fin 7) :
    seedPresent orbitNodes s = true := by
  exact E8OrbitCertificate.seed_present_direct s

theorem seed_index_lt_orbitNodes_size (s : Fin 7) :
    (s : Nat) < orbitNodes.size := by
  exact E8OrbitCertificate.seed_index_lt s

theorem orbitNodes_seed_label (s : Fin 7) :
    (orbitNodes[s]'(seed_index_lt_orbitNodes_size s)).label =
      seedLabel s := by
  exact E8OrbitCertificate.orbit_nodes_seed_label s

end Submission.E8OrbitStructure
