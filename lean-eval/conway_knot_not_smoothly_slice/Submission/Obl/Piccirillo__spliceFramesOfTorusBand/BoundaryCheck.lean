-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/BoundaryCheck.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate

/-- Partition directed edges by the low bits of their first vertex before checking each small permutation. -/
def bucketPerm : (depth : ℕ) → Rim → Rim → Bool
  | 0, x, y => x.isPerm y
  | n+1, x, y =>
    let p := fun e : ℕ × ℕ => (e.1 >>> n)%2 == 0
    bucketPerm n (x.filter p) (y.filter p) &&
      bucketPerm n (x.filter (fun e => !p e)) (y.filter (fun e => !p e))

private theorem bucketPerm_sound (n : ℕ) {x y : Rim} (h : bucketPerm n x y = true) : x.Perm y := by
  induction n generalizing x y with
  | zero => exact List.isPerm_iff.mp h
  | succ n ih =>
    let p := fun e : ℕ × ℕ => (e.1 >>> n)%2 == 0
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp h
    exact (List.filter_append_perm p x).symm.trans (((ih f).append (ih g)).trans (List.filter_append_perm p y))

theorem cancelsInternal_of_buckets (depth : ℕ) {es rim : Rim}
    (h : bucketPerm depth (es ++ rim.map Prod.swap) (es.map Prod.swap ++ rim) = true) :
    CancelsInternal es rim := bucketPerm_sound depth h

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate
