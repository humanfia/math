-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/PickupTapes/Indexed.lean.
import Submission.Lib.IntegralPolygonMoves

namespace Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes

open Submission.Lib.IntegralPolygonMoves Submission.Lib.KirbyBands

/-- Read an elementary edit using a table of lattice vertices. -/
def decode (table : ℕ → Vertex) : ℕ × ℕ → Edit
  | (0, k) => .turn k
  | (1, k) => .grow (table k)
  | _ => .shrink

def moveIndices : ℕ × ℕ → List ℕ → List ℕ
  | (0, k), xs => xs.rotate k
  | (1, k), a::b::xs => a::k::b::xs
  | (1, _), xs => xs
  | (_, _), a::_::b::xs => a::b::xs
  | _, xs => xs

private theorem map_move (table : ℕ → Vertex) (e : ℕ × ℕ) (p : List ℕ) :
    (decode table e).apply (p.map table) = (moveIndices e p).map table := by
  rcases e with ⟨n,k⟩
  rcases n with _ | _ | n
  · simp [decode, moveIndices, Edit.apply, List.map_rotate]
  · rcases p with _ | ⟨a, _ | ⟨b,xs⟩⟩ <;> rfl
  · rcases p with _ | ⟨a, _ | ⟨c, _ | ⟨b,xs⟩⟩⟩ <;> rfl

theorem map_end (table : ℕ → Vertex) (p : List ℕ) (t : List (ℕ × ℕ)) :
    endpoint (p.map table) (t.map (decode table)) =
      (t.foldl (fun xs e => moveIndices e xs) p).map table := by
  induction t generalizing p with
  | nil => rfl
  | cons e es ih =>
    change endpoint ((decode table e).apply (p.map table)) (es.map (decode table)) = _
    rw [map_move, ih]
    rfl

theorem simple_at_end {p q : Loop} (hp : Simple p) (h : Lib.IntegralPolygonMoves.Path p q) : Simple q := by
  cases h with
  | refl => exact hp
  | tail _ s => exact s.2

theorem append_paths {p q r : Loop}
    (first : Simple p → Lib.IntegralPolygonMoves.Path p q)
    (last : Simple q → Lib.IntegralPolygonMoves.Path q r) (hp : Simple p) :
    Lib.IntegralPolygonMoves.Path p r :=
  (first hp).trans (last (simple_at_end hp (first hp)))

theorem reverse_path {p q : Loop} (hp : Simple p) (h : Lib.IntegralPolygonMoves.Path p q) : Lib.IntegralPolygonMoves.Path q p := by
  induction h with
  | refl => exact .refl
  | tail h s ih =>
    refine .head ⟨?_, simple_at_end hp h⟩ ih
    rcases s.1 with eq | h | h
    · exact Or.inl eq.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

end Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes
