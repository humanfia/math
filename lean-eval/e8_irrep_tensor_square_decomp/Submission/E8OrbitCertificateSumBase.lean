import Submission.E8OrbitCertificateEntriesBase

namespace Submission.E8OrbitCertificateSumBase

open Submission.E8OrbitData
open Submission.E8OrbitCertificateEntriesBase

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

@[irreducible] def packedMultiplicityAt (index : Nat) : Nat :=
  nodeMultiplicity (packedNodeAt index)

@[irreducible] def packedSumRange (start count : Nat) : Nat :=
  ∑ offset ∈ Finset.range count, packedMultiplicityAt (start + offset)

theorem packedSumRange_add (start a b : Nat) :
    packedSumRange start (a + b) =
      packedSumRange start a + packedSumRange (start + a) b := by
  simp only [packedSumRange, Finset.sum_range_add, Nat.add_assoc]

theorem orbit_sum_eq_packed : orbitSum = packedSumRange 0 56881 := by
  change (∑ i : Fin orbitNodes.size,
      nodeMultiplicity orbitNodes[i]) = packedSumRange 0 56881
  have hnode (i : Fin orbitNodes.size) :
      orbitNodes[i] = packedNodeAt i := by
    rw [← getElem!_pos orbitNodes i i.isLt]
    exact orbit_nodes_getElem_bang i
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

end Submission.E8OrbitCertificateSumBase
