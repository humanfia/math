import Submission.E8OrbitCertificateEntriesBase

namespace Submission.E8OrbitCertificateClosedBase

open Submission.E8OrbitData
open Submission.E8OrbitCertificateEntriesBase
open Submission.E8WeylReduce

@[reducible] def closedRange (start stop : Nat) : Bool :=
  checkRange closedPackedIndex start (stop - start)

theorem checkRange_add (f : Nat → Bool) (start a b : Nat) :
    checkRange f start (a + b) =
      (checkRange f start a && checkRange f (start + a) b) := by
  induction a generalizing start with
  | zero => simp [checkRange]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [checkRange]
      rw [ih]
      have hindex : start + 1 + a = start + Nat.succ a := by
        omega
      simp only [Bool.and_assoc, hindex]

theorem closedRange_append {start mid stop : Nat}
    (hstart : start ≤ mid) (hstop : mid ≤ stop)
    (hleft : closedRange start mid = true)
    (hright : closedRange mid stop = true) :
    closedRange start stop = true := by
  unfold closedRange at hleft hright ⊢
  have hcount :
      stop - start = (mid - start) + (stop - mid) := by
    omega
  have hmid : start + (mid - start) = mid := by
    omega
  rw [hcount, checkRange_add, hmid, hleft, hright]
  rfl

theorem closed_node_eq_closed_packed (i : Nat) (hi : i < orbitNodes.size) :
    closedNode orbitMap orbitNodes orbitNodes[i] = closedPackedIndex i := by
  have hnode : orbitNodes[i] = packedNodeAt i := by
    rw [← getElem!_pos orbitNodes i hi]
    exact orbit_nodes_getElem_bang i
  unfold closedNode closedPackedIndex
  rw [orbit_nodes_size, orbit_packed_size]
  have hnodes : (fun index => orbitNodes[index]!) = packedNodeAt := by
    funext index
    exact orbit_nodes_getElem_bang index
  rw [hnodes]
  have hreflect : (fun j q => q.reflect j) = reflectPackedFast := by
    funext j q
    exact (reflectPackedFast_eq_reflect j q).symm
  rw [hreflect]
  have hlabels :
      (fun p q : PackedLabel => decide (p = q)) = packedLabelEqFast := by
    funext p q
    exact (packedLabelEqFast_eq_decide p q).symm
  rw [hlabels, hnode]

theorem closed_of_range {start stop i : Nat}
    (h : closedRange start stop = true)
    (hi : i < orbitNodes.size) (hstart : start ≤ i) (hstop : i < stop) :
    closedNode orbitMap orbitNodes orbitNodes[i] = true := by
  rw [closed_node_eq_closed_packed i hi]
  apply checkRange_of_true h hstart
  omega

end Submission.E8OrbitCertificateClosedBase
