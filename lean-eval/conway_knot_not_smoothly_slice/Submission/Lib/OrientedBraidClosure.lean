import Submission.Lib.RibbonPresentation

/-! Oriented polygonal closures of braid words, including links with several components. -/

namespace Submission.Lib.OrientedBraidClosure

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RibbonPresentation

/-- Start a pass at p and record its top vertex, crossing slabs and return
arc. The next pass supplies the next top vertex, including at cyclic closure. -/
noncomputable def strandPass (w : List ℤ) (p : ℕ) : ℕ × List R3 :=
  let s := applyWord ⟨p, [mkR3 p 0 0]⟩ w 0
  (s.pos, s.vertices ++ [mkR3 s.pos 100 (-(w.length : ℝ)), mkR3 s.pos 100 0])

/-- Follow a component until the traversal returns to its own starting strand. -/
noncomputable def circuit (w : List ℤ) (start : ℕ) : ℕ → ℕ → List R3
  | 0, _ => []
  | fuel + 1, p =>
    let (q, vertices) := strandPass w p
    if q = start then vertices else vertices ++ circuit w start fuel q

/-- An unused strand in an empty braid closes around a unit-depth slab. -/
noncomputable def vertices (a : Diagram) (i : Fin a.strands) : List R3 :=
  let p := i.val + 1
  if a.word = [] then
    [mkR3 p 0 0, mkR3 p 0 (-1), mkR3 p 100 (-1), mkR3 p 100 0]
  else circuit a.word p a.strands p

/-- The curve takes one positive turn of the component in time one. -/
noncomputable def component (a : Diagram) (i : Fin a.strands) (t : ℝ) : R3 :=
  let v := vertices a i
  plCurve v (t * v.length)

/-- The ambient map carries one oriented loop to the other up to an
increasing reparametrization of the circle. -/
def Carries (f : R3 → R3) (u v : ℝ → R3) : Prop :=
  ∃ s : ℝ ≃o ℝ, (∀ t, s (t + 1) = s t + 1) ∧ ∀ t, f (u t) = v (s t)

/-- One ambient isotopy matches all components, with both links accounted for.
Different choices of starting strand on one component only change the parameter. -/
def Isotopic (a b : Diagram) : Prop :=
  ∃ H : TopAmbientIsotopy,
    (∀ i, ∃ j, Carries (H.H 1) (component a i) (component b j)) ∧
    (∀ j, ∃ i, Carries (H.H 1) (component a i) (component b j))

end Submission.Lib.OrientedBraidClosure
