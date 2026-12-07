import Submission.E8OrbitCertificateSize
import Submission.E8OrbitCertificateEntriesBase

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem seed_index_lt (s : Fin 7) :
    (s : Nat) < orbitNodes.size := by
  rw [orbit_nodes_size]
  omega

theorem orbit_nodes_seed_label (s : Fin 7) :
    (orbitNodes[s]'(seed_index_lt s)).label = seedLabel s := by
  have hnode :
      orbitNodes[(s : Nat)]! = packedNodeAt (s : Nat) :=
    E8OrbitCertificateEntriesBase.orbit_nodes_getElem_bang s
  rw [getElem!_pos orbitNodes (s : Nat) (seed_index_lt s)] at hnode
  calc
    (orbitNodes[s]'(seed_index_lt s)).label =
        (packedNodeAt (s : Nat)).label :=
      congrArg OrbitNode.label hnode
    _ = seedLabel s := by
      fin_cases s <;> rfl

theorem seed_present_direct (s : Fin 7) :
    seedPresent orbitNodes s = true := by
  simpa [seedPresent, seed_index_lt] using orbit_nodes_seed_label s

theorem orbit_seeds : orbitSeedsPresent = true := by
  simp [orbitSeedsPresent, seed_present_direct]

end Submission.E8OrbitCertificate
