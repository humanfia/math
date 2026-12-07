import Submission.Lib.RectangularDiagrams

/-! The spatial grid, its opened rows and its braid reading carry the same set of
labels: three points for each slot at the cut. -/

namespace Submission.Lib.GridReturnMarks

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set
open Submission.Lib.RectangularDiagrams Submission.Lib.OrientedBraidClosure
open Submission.Lib.OrientedPolygonMoves
open scoped unitInterval

structure MarkedCarrier (ι : Type) where
  carrier : Set R3
  mark : ι → R3

/-- A motion keeps the same cyclic vertex list lengths. Each labelled point
uses the same polygon and clock at the two ends of the motion. -/
def VertexMotion {ι : Type} (A B : MarkedCarrier ι) : Prop :=
  ∃ (n : ℕ) (P : unitInterval → Fin n → PLKnot),
    (∀ t i, (P t i).vertices.length = (P 0 i).vertices.length) ∧
    (∀ i (k : Fin (P 0 i).vertices.length),
      Continuous fun t => (P t i).vertices.getD k.val 0) ∧
    (∀ t i, (P t i).IsSimple) ∧
    (∀ t i j, i ≠ j → Disjoint (P t i).image (P t j).image) ∧
    (⋃ i, (P 0 i).image) = A.carrier ∧ (⋃ i, (P 1 i).image) = B.carrier ∧
    ∀ k, ∃ i s, loop (P 0 i) s = A.mark k ∧ loop (P 1 i) s = B.mark k

/-- The ambient map takes the entire carrier onto the other and respects every label. -/
def Matches {ι : Type} (h : R3 → R3) (A B : MarkedCarrier ι) : Prop :=
  h '' A.carrier = B.carrier ∧ ∀ k, h (A.mark k) = B.mark k

/-- The row paired with braid slot i+1 on both end pages. -/
def cutRow (G : Grid) (i : Fin G.index) : G.Slot :=
  (G.active 0).orderEmbOfFin rfl i

noncomputable section

def quarter (k : Fin 3) : ℝ := ((k.val : ℝ) + 1) / 4

/-- Use a quarter, half and three quarters of the backward row, in the X-to-O direction. -/
def spatial (G : Grid) : MarkedCarrier (Fin G.index × Fin 3) where
  carrier := ⋃ P ∈ G.link, P.image
  mark k :=
    let r := cutRow G k.1
    let a : ℝ := (G.xRow.symm r).val
    let b : ℝ := (G.oRow.symm r).val
    mkR3 r.val 0 (-(a + quarter k.2 * (b - a)))

/-- A block includes the terminal ground X of the next block. A backward row
travels around the two end pages and the far side of its row rectangle. -/
def openedBlock (G : Grid) (c : G.Slot) : List R3 :=
  let r : ℝ := (G.xRow c).val
  let z : ℝ := -(G.size.val : ℝ)
  let detour := if G.next c < c then
    [mkR3 r 0 z, mkR3 r 100 z, mkR3 r 100 1, mkR3 r 0 1] else []
  let corners := G.corners c
  corners.take 1 ++ detour ++ corners.drop 1 ++ (G.corners (G.next c)).take 1

/-- Union of the open-chain blocks, marked on the rising side of each return. -/
def opened (G : Grid) : MarkedCarrier (Fin G.index × Fin 3) where
  carrier := ⋃ c : G.Slot, ⋃ e ∈ (openedBlock G c).zip (openedBlock G c).tail,
    segment ℝ e.1 e.2
  mark k := mkR3 (cutRow G k.1).val (100 * quarter k.2) (-(G.size.val : ℝ))

/-- The actual closure circuits, marked on the rising bottom return in each slot.
The empty word has depth one. -/
def reading (G : Grid) : MarkedCarrier (Fin G.index × Fin 3) where
  carrier := ⋃ i, range (component G.diagram i)
  mark k := mkR3 ((k.1.val : ℝ) + 1) (100 * quarter k.2)
    (-((max 1 G.diagram.word.length : ℕ) : ℝ))

end

end Submission.Lib.GridReturnMarks
