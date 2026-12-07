import Submission.E8OrbitCertificateBasic
import Submission.E8OrbitCertificateMap
import Submission.E8OrbitCertificateClosed
import Submission.E8OrbitCertificateEntries

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData

theorem orbit_facts :
    orbitState.head = 56881 ∧
      orbitNodes.size = 56881 ∧
      orbitMap.size = 56881 ∧
      orbitSum = 779247 ∧
      orbitClosed = true ∧
      orbitEntriesValid = true ∧
      orbitSeedsPresent = true := by
  exact ⟨orbit_head, orbit_nodes_size, orbit_map_size, orbit_sum,
    orbit_closed, orbit_entries_valid, orbit_seeds⟩

end Submission.E8OrbitCertificate
