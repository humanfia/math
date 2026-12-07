import Submission.E8OrbitData

namespace Submission.E8OrbitCertificateEntriesBase

open Submission.E8OrbitData
open Submission.E8WeylReduce

@[reducible] def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | start, count + 1 => f start && checkRange f (start + 1) count

@[reducible] def entriesRange (start stop : Nat) : Bool :=
  checkRange validPackedIndex start (stop - start)

theorem orbit_packed_size : orbitPacked.size = 56881 := by
  simp only [orbitPacked, Array.size_map, Array.size_range]

theorem orbit_nodes_size : orbitNodes.size = orbitPacked.size := by
  simp only [orbitNodes, Array.size_map]

theorem orbit_nodes_getElem_bang (index : Nat) :
    orbitNodes[index]! = packedNodeAt index := by
  by_cases hi : index < orbitPacked.size
  · have hi' : index < orbitNodes.size := by
      simpa only [orbit_nodes_size] using hi
    have hi56881 : index < 56881 := by
      simpa only [orbit_packed_size] using hi
    unfold packedNodeAt
    rw [if_pos hi56881, getElem!_pos orbitNodes index hi']
    simp only [orbitNodes, Array.getElem_map, orbitPacked,
      Array.getElem_range]
  · have hi' : ¬index < orbitNodes.size := by
      simpa only [orbit_nodes_size] using hi
    have hi56881 : ¬index < 56881 := by
      simpa only [orbit_packed_size] using hi
    unfold packedNodeAt
    rw [if_neg hi56881, getElem!_neg orbitNodes index hi']

theorem valid_index_eq_valid_packed (index : Nat) :
    validIndex orbitMap orbitNodes index = validPackedIndex index := by
  unfold validIndex validPackedIndex
  rw [orbit_nodes_size, orbit_packed_size]
  have hnodes : (fun i => orbitNodes[i]!) = packedNodeAt := by
    funext i
    exact orbit_nodes_getElem_bang i
  rw [hnodes]
  have hseeds : seedLabel = seedLabelFast := by
    funext seed
    exact (seedLabelFast_eq_seedLabel seed).symm
  rw [hseeds]
  have hreflect : (fun i p => p.reflect i) = reflectPackedFast := by
    funext i p
    exact (reflectPackedFast_eq_reflect i p).symm
  rw [hreflect]
  have hlabels :
      (fun p q : PackedLabel => decide (p = q)) = packedLabelEqFast := by
    funext p q
    exact (packedLabelEqFast_eq_decide p q).symm
  rw [hlabels]
  have hseedEq :
      (fun s t : Fin 7 => decide (s = t)) = fin7EqFast := by
    funext s t
    exact (fin7EqFast_eq_decide s t).symm
  rw [hseedEq]

theorem checkRange_of_true {f : Nat → Bool} {start count i : Nat}
    (h : checkRange f start count = true)
    (hstart : start ≤ i) (hstop : i < start + count) :
    f i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
      simp only [checkRange, Bool.and_eq_true] at h
      by_cases hi : i = start
      · subst i
        exact h.1
      · exact ih h.2 (by omega) (by omega)

theorem valid_of_range {start stop i : Nat}
    (h : entriesRange start stop = true)
    (hstart : start ≤ i) (hstop : i < stop) :
    validPackedIndex i = true := by
  apply checkRange_of_true h hstart
  omega

end Submission.E8OrbitCertificateEntriesBase
