import Submission.Obl.Piccirillo__shearedBandToGrid.GeometryData

namespace Submission.Obl.Piccirillo__shearedBandToGrid.Mesh

open Set MeshKnots

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def digit (n : ℕ) (e : ℕ × ℕ) : Bool := (512*e.1+e.2).testBit n

/-- Compare multisets of edges by recursively partitioning their integer keys. -/
private def sameEdges : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | 0, l, r => l == r
  | _+1, [], r => r.isEmpty
  | _+1, [a], r => [a] == r
  | n+1, a::b::xs, r =>
    let l := a::b::xs
    sameEdges n (l.filter (digit n)) (r.filter (digit n)) &&
    sameEdges n (l.filter (fun e => !digit n e)) (r.filter (fun e => !digit n e))

private theorem sameEdges_sound (n) (l r : List (ℕ × ℕ)) (h : sameEdges n l r = true) : l.Perm r := by
  induction n generalizing l r with
  | zero => exact List.Perm.of_eq (eq_of_beq h)
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨b,xs⟩⟩
    · obtain rfl : r = [] := List.isEmpty_iff.mp h
      rfl
    · exact List.Perm.of_eq (eq_of_beq h)
    · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
      exact (List.filter_append_perm (digit n) _).symm.trans
        (((ih _ _ u).append (ih _ _ v)).trans (List.filter_append_perm _ _))

theorem boundary : BalancedBoundary faces (squareRim 411 412 413 414) := by
  apply sameEdges_sound 18
  decide +kernel

end Submission.Obl.Piccirillo__shearedBandToGrid.Mesh
