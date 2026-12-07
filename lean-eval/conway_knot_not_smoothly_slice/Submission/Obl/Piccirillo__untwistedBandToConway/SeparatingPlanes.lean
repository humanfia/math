import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMovie

namespace Submission.Obl.Piccirillo__untwistedBandToConway

open Set AffineMap Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Vertex Vec separates separates_sound edges_zip)

abbrev Labels := List ℕ
abbrev LabelEdge := ℕ × ℕ

def drawing (v : ℕ → Vertex) (p : Labels) : Loop := p.map (fun i => (v i).point)

def edgeOf (v : ℕ → Vertex) (e : LabelEdge) : Edge := ((v e.1).point, (v e.2).point)

def sides (p : Labels) := p.zip (p.rotate 1)

theorem edges_drawing (v : ℕ → Vertex) (p : Labels) :
    edges (drawing v p) = (sides p).map (edgeOf v) := by
  rw [edges_zip]
  simp only [drawing, sides, ← List.map_rotate, List.zip_map]
  rfl

/-- Each complementary edge has one integer supporting plane in the certificate. -/
def wallTest (v : ℕ → Vertex) (a b c : ℕ) : List LabelEdge → List Vec → Bool
  | [], [] => true
  | e :: es, w :: ws =>
    separates w (v a) (v c) (v b) (v e.1) (v e.2) && wallTest v a b c es ws
  | _, _ => false

theorem clear_of_walls {v : ℕ → Vertex} {a b c : ℕ} {rest : List LabelEdge} {ws : List Vec}
    (h : wallTest v a b c rest ws = true) :
    ∀ e ∈ rest.map (edgeOf v), ∀ t ∈ Icc (0 : ℚ) 1,
      lineMap e.1 e.2 t ∈ convexHull ℚ ({(v a).point,(v b).point,(v c).point} : Set Point) →
        (t = 0 ∧ e.1 = (v b).point) ∨ (t = 1 ∧ e.2 = (v a).point) := by
  induction rest generalizing ws with
  | nil => simp
  | cons e es ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp h
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact fun _ ht hm => separates_sound he ht hm
      · exact ih hs f hf

end Submission.Obl.Piccirillo__untwistedBandToConway
