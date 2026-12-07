import Submission.E8OrbitSemanticsMultiplicity
import Submission.E8OrbitCertificateClosedSharded

namespace Submission.E8OrbitSemantics

open Submission.E8OrbitData
open Submission.E8OrbitCertificateEntriesBase
open Submission.E8OrbitCertificateClosedBase
open Submission.E8OrbitCertificateClosedSharded
open Submission.E8WeightLabels Submission.E8WeylReduce
open Submission.E8WeightOrbit

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem and_eq_true_facts (a b : Bool)
    (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem reflectedPresent_of_closed
    (map : OrbitMap) (nodeCount : Nat) (nodeAt : Nat → OrbitNode)
    (reflect : Fin 8 → PackedLabel → PackedLabel)
    (labelEq : PackedLabel → PackedLabel → Bool)
    (node : OrbitNode)
    (hclosed :
      closedNodeCore map nodeCount nodeAt reflect labelEq node = true)
    (j : Fin 8) :
    reflectedPresentCore map nodeCount nodeAt reflect labelEq
      node.label j = true := by
  unfold closedNodeCore at hclosed
  have h7 := and_eq_true_facts _ _ hclosed
  have h6 := and_eq_true_facts _ _ h7.1
  have h5 := and_eq_true_facts _ _ h6.1
  have h4 := and_eq_true_facts _ _ h5.1
  have h3 := and_eq_true_facts _ _ h4.1
  have h2 := and_eq_true_facts _ _ h3.1
  have h1 := and_eq_true_facts _ _ h2.1
  fin_cases j
  · exact h1.1
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact h4.2
  · exact h5.2
  · exact h6.2
  · exact h7.2

theorem closedPackedIndex_of_lt (i : Nat) (hi : i < 56881) :
    closedPackedIndex i = true := by
  apply checkRange_of_true closed_all (by omega)
  simpa only [Nat.zero_add, Nat.sub_zero] using hi

theorem reflected_node (i : OrbitIndex) (j : Fin 8) :
    ∃ k : OrbitIndex,
      orbitNodes[(k : Nat)]!.label.get =
        reflectLabel j orbitNodes[(i : Nat)]!.label.get := by
  have hclosed : closedPackedIndex (i : Nat) = true :=
    closedPackedIndex_of_lt i (by
      simpa only [orbit_nodes_size, orbit_packed_size] using i.isLt)
  have hreflect :
      reflectedPresentCore orbitMap 56881 packedNodeAt
        reflectPackedFast packedLabelEqFast
        (packedNodeAt (i : Nat)).label j = true := by
    apply reflectedPresent_of_closed
    simpa only [closedPackedIndex] using hclosed
  let q := reflectPackedFast j (packedNodeAt (i : Nat)).label
  let k := orbitMap.getD (packedKey q) 56881
  change (decide (k < 56881) &&
    packedLabelEqFast (packedNodeAt k).label q) = true at hreflect
  have hreflect := and_eq_true_facts _ _ hreflect
  have hk : k < 56881 := of_decide_eq_true hreflect.1
  have hlabelFast :
      packedLabelEqFast (packedNodeAt k).label q = true :=
    hreflect.2
  rw [packedLabelEqFast_eq_decide] at hlabelFast
  have hlabel : (packedNodeAt k).label = q :=
    of_decide_eq_true hlabelFast
  have hkNodes : k < orbitNodes.size := by
    simpa only [orbit_nodes_size, orbit_packed_size] using hk
  refine ⟨⟨k, hkNodes⟩, ?_⟩
  rw [orbit_nodes_getElem_bang k,
    orbit_nodes_getElem_bang (i : Nat), hlabel]
  simp only [q, reflectPackedFast_eq_reflect, PackedLabel.get_reflect]

theorem seed_index_lt_orbitNodes_size (s : Fin 7) :
    (s : Nat) < orbitNodes.size := by
  rw [orbit_nodes_size, orbit_packed_size]
  omega

theorem orbitNode_seed_label (s : Fin 7) :
    orbitNodes[(s : Nat)]!.label = seedLabel s := by
  rw [orbit_nodes_getElem_bang]
  fin_cases s <;> rfl

theorem reachable_has_node (s : Fin 7) {l : ZLabel}
    (h : Reachable (seedLabel s).get l) :
    ∃ i : OrbitIndex, orbitNodes[(i : Nat)]!.label.get = l := by
  induction h with
  | refl =>
      let i : OrbitIndex := ⟨s, seed_index_lt_orbitNodes_size s⟩
      refine ⟨i, ?_⟩
      change orbitNodes[(s : Nat)]!.label.get = (seedLabel s).get
      rw [orbitNode_seed_label]
  | tail hxy hyz ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, rfl⟩ := hyz
      obtain ⟨k, hk⟩ := reflected_node i j
      refine ⟨k, ?_⟩
      rw [hk, hi]

end Submission.E8OrbitSemantics
