import Submission.E8OrbitCertificateSum

namespace Submission.E8OrbitCertificate

open Submission.E8OrbitData
open Submission.E8OrbitCertificateEntriesBase
open Submission.E8OrbitCertificateSumBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem orbit_sum_runtime_eq_packed :
    (∑ i : Fin orbitNodes.size,
      nodeMultiplicity orbitNodes[(i : Nat)]!) =
      packedSumRange 0 56881 := by
  have hnode (i : Fin orbitNodes.size) :
      orbitNodes[(i : Nat)]! = packedNodeAt i :=
    orbit_nodes_getElem_bang i
  simp_rw [hnode]
  calc
    (∑ i : Fin orbitNodes.size, nodeMultiplicity (packedNodeAt i)) =
        ∑ i ∈ Finset.range orbitNodes.size,
          nodeMultiplicity (packedNodeAt i) :=
      Fin.sum_univ_eq_sum_range
        (fun i => nodeMultiplicity (packedNodeAt i)) orbitNodes.size
    _ = packedSumRange 0 56881 := by
      rw [orbit_nodes_size, orbit_packed_size]
      simp only [packedSumRange, packedMultiplicityAt, Nat.zero_add]

theorem orbit_sum_runtime :
    (∑ i : Fin orbitNodes.size,
      nodeMultiplicity orbitNodes[(i : Nat)]!) = 779247 := by
  exact orbit_sum_runtime_eq_packed.trans
    (orbit_sum_eq_packed.symm.trans orbit_sum)

end Submission.E8OrbitCertificate
