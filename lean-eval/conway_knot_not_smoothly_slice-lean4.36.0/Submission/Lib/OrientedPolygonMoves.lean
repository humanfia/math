import Submission.Lib.OrientedBraidClosure
import Submission.Lib.PolygonalMoves

/-! Finite families of oriented polygons and elementary moves relative to the other components. -/

namespace Submission.Lib.OrientedPolygonMoves

open LeanEval.KnotTheory
open Submission.Lib.OrientedBraidClosure Submission.Lib.PolygonalMoves
open Submission.Lib.RibbonPresentation

/-- Traverse the vertices in list order once in unit time. -/
noncomputable def loop (P : PLKnot) (t : ℝ) : R3 :=
  plCurve P.vertices (t * P.vertices.length)

/-- Each polygon is simple and different members of the family have disjoint images. -/
def IsLink (L : Set PLKnot) : Prop :=
  L.Finite ∧ (∀ P ∈ L, P.IsSimple) ∧ L.Pairwise (fun P Q => Disjoint P.image Q.image)

/-- Every chosen polygon is an actual circuit list and every starting strand traverses
one of the chosen polygons with its given orientation. -/
def Represents (d : Diagram) (L : Set PLKnot) : Prop :=
  (∀ P ∈ L, ∃ i, P.vertices = vertices d i) ∧
  ∀ i, ∃ P ∈ L, Carries id (component d i) (loop P)

/-- The map matches oriented components in both directions. -/
def CarriesLink (f : R3 → R3) (L M : Set PLKnot) : Prop :=
  (∀ P ∈ L, ∃ Q ∈ M, Carries f (loop P) (loop Q)) ∧
  ∀ Q ∈ M, ∃ P ∈ L, Carries f (loop P) (loop Q)

/-- Change the parametrizations of an oriented link or expand one directed edge
across a triangle disjoint from all the other components. In an expansion the
first three vertices of the new list are the corners of the supporting disk. -/
inductive Step : Set PLKnot → Set PLKnot → Prop where
  | reparam {L M : Set PLKnot} (source : IsLink L) (target : IsLink M)
      (oriented : CarriesLink id L M) : Step L M
  | expand (S : Set PLKnot) (P Q : PLKnot) (old : P ∉ S) (newPoly : Q ∉ S)
      (source : IsLink (insert P S)) (target : IsLink (insert Q S))
      (triangle : TriangleExpansion P Q)
      (clear : ∀ R ∈ S, Disjoint (convexHull ℝ {v | v ∈ Q.vertices.take 3}) R.image) :
      Step (insert P S) (insert Q S)

end Submission.Lib.OrientedPolygonMoves
