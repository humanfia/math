-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarGaps.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PathRegions

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

def pole : Bool → Fin n → D.Hit
  | false, i => D.firstHit ⟨i,0⟩
  | true, i => D.lastHit ⟨i,Fin.last (D.gaps i).cuts.card⟩

def polePage : (b : Bool) → (i : Fin n) → (D.hitEdge (D.pole b i)).Page
  | false, i => D.endPage _ _ (Or.inl (rfl : D.pole false i = D.firstHit ⟨i,0⟩))
  | true, i => D.endPage _ _ (Or.inr (rfl : D.pole true i = D.lastHit ⟨i,Fin.last (D.gaps i).cuts.card⟩))

/-- The boundary-edge intervals in order of true radial height. Consecutive
path endpoints bound their actual straight closing segment in space. -/
structure PolarGaps (b : Bool) where
  edge : CoarseEdge K
  page : edge.Page
  onlyPage : ∀ u : edge.Page, u = page
  gaps : Fin (n+1) ≃ D.EdgeGap edge
  mark : ∀ i, D.hitEdge (D.pole b i) = edge
  neighbors : ∀ i (a : D.OnEdge edge), a.val = D.pole b i →
    ({(D.neighbors edge a).before,(D.neighbors edge a).after} : Set (D.EdgeGap edge)) =
      {gaps i.castSucc,gaps i.succ}
  corner : ∀ j : Fin (n+1), j = 0 ∨ j = Fin.last n →
    ∃ x ∈ edge.val, x ∈ D.closedSeam edge (gaps j)
  connector : ∀ i j : Fin n, i.succ = j.castSucc →
    D.closedSeam edge (gaps i.succ) = segment ℝ (D.point (D.pole b i)) (D.point (D.pole b j))

namespace PolarGaps

variable {D} {b : Bool} (S : D.PolarGaps b)

noncomputable def label (j : Fin (n+1)) : D.Region := D.region (D.seamTile S.edge (S.gaps j) S.page)

theorem pole_neighbors (i : Fin n) :
    D.neighboringRegions (D.pole b i) (D.polePage b i) = {S.label i.castSucc,S.label i.succ} := by
  let h := D.pole b i
  have gen (e : CoarseEdge K) (eq : D.hitEdge h = e) (v : e.Page) (one : ∀ u : e.Page, u = v)
      (lo hi : D.EdgeGap e) (next : ∀ a : D.OnEdge e, a.val = h →
        ({(D.neighbors e a).before,(D.neighbors e a).after} : Set (D.EdgeGap e)) = {lo,hi}) :
      D.neighboringRegions h (D.polePage b i) =
        {D.region (D.seamTile e lo v),D.region (D.seamTile e hi v)} := by
    subst e
    rw [← one (D.polePage b i)]
    let f (j : D.EdgeGap (D.hitEdge h)) := D.region (D.seamTile _ j (D.polePage b i))
    have both := congrArg (Set.image f) (next (D.selfHit h) rfl)
    simp only [Set.image_pair] at both
    exact both
  exact gen S.edge (S.mark i) S.page S.onlyPage _ _ (S.neighbors i)

end PolarGaps

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
