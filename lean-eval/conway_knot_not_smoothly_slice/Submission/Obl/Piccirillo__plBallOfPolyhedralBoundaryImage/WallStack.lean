import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TouchingPolygons

open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
open Slicing

/-- One polygonal wall between two consecutive marked heights. -/
structure StackWall where
  loop : PolygonalCircle
  lo : ℝ
  hi : ℝ

def StackWall.band (w : StackWall) : Set ℝ := Icc w.lo w.hi

def StackWall.side (w : StackWall) : Set (Plane × ℝ) := w.loop.carrier ×ˢ w.band

def StackWall.openSide (w : StackWall) : Set (Plane × ℝ) := w.loop.carrier ×ˢ Ioo w.lo w.hi

theorem StackWall.isClosed_side (w : StackWall) : IsClosed w.side :=
  w.loop.isClosed_carrier.prod isClosed_Icc

/-- The rims may coincide along arcs in a shared end plane. Only walls meeting
at a common height must have nested disks or disjoint open interiors. -/
structure WallStack (H : Finset ℝ) (F : Finset StackWall) : Prop where
  increasing : ∀ w ∈ F, w.lo < w.hi
  ends : ∀ w ∈ F, w.lo ∈ H ∧ w.hi ∈ H
  clear : ∀ w ∈ F, Disjoint (Ioo w.lo w.hi) (H : Set ℝ)
  separated : ∀ w ∈ F, ∀ k ∈ F, w ≠ k → Disjoint w.openSide k.side
  compatible : ∀ w ∈ F, ∀ k ∈ F, (w.band ∩ k.band).Nonempty → NestedOrDisjoint w.loop k.loop

/-- A wall cell is permitted to disappear on either side of a horizontal cut.
All sheets contained in the finitely many panel planes are allowed. -/
def StackedPanels (H : Finset ℝ) (F : Finset StackWall) (S : Set (Plane × ℝ)) : Prop :=
  ∀ x ∈ S, x.2 ∈ H ∨ ∃ w ∈ F, x ∈ w.openSide

theorem WallStack.mono {H : Finset ℝ} {F G : Finset StackWall} (h : WallStack H F)
    (ss : G ⊆ F) : WallStack H G where
  increasing w hw := h.increasing w (ss hw)
  ends w hw := h.ends w (ss hw)
  clear w hw := h.clear w (ss hw)
  separated w hw k hk := h.separated w (ss hw) k (ss hk)
  compatible w hw k hk := h.compatible w (ss hw) k (ss hk)

/-- The innermost permitted cell has clean open disk at both its endpoints,
even when the two adjacent slab families touch in those planes. -/
theorem WallStack.innermost {H : Finset ℝ} {F : Finset StackWall} (h : WallStack H F)
    (hne : F.Nonempty) : ∃ w ∈ F, ∀ k ∈ F, (w.band ∩ k.band).Nonempty →
      Disjoint w.loop.interiorRegion k.loop.carrier := by
  classical
  obtain ⟨w,hw,hmin⟩ := F.finite_toSet.exists_minimalFor (fun w : StackWall => w.loop.closedRegion)
    (F : Set StackWall) hne
  exact ⟨w,hw,fun k hk meet => (h.compatible w hw k hk meet).minimal_interior (hmin hk)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Prism
