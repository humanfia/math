-- Adapted from this LOT tree, o154/0382086 at 0382086, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PathRegions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CutRegions

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

noncomputable def neighboringRegions (h : D.Hit) (u : (D.hitEdge h).Page) : Set D.Region :=
  {D.region (D.seamTile _ (D.nextTo h).before u),D.region (D.seamTile _ (D.nextTo h).after u)}

theorem arcRegions_at_end (fin : K.faces.Finite) (a : D.Arc) (h : D.Hit)
    (endpt : h = D.firstHit a ∨ h = D.lastHit a) :
    D.arcRegions a = D.neighboringRegions h (D.endPage a h endpt) := by
  ext r
  constructor
  · rintro ⟨v,touch,rfl⟩
    rcases (D.touches_at_end fin a h endpt v).mp touch with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (eq | eq)
    · refine ⟨_,(D.touches_at_end fin a h endpt _).mpr (Or.inl rfl),eq.symm⟩
    · refine ⟨_,(D.touches_at_end fin a h endpt _).mpr (Or.inr rfl),eq.symm⟩

theorem neighboringRegions_agree (h : D.Hit) (pages : Nat.card (D.hitEdge h).Page = 2)
    (u v : (D.hitEdge h).Page) : D.neighboringRegions h u = D.neighboringRegions h v := by
  let e : TwoPage K := ⟨D.hitEdge h,pages⟩
  exact congrArg₂ (fun x y : D.Region => ({x,y} : Set D.Region))
    (D.same_region e (D.nextTo h).before u v) (D.same_region e (D.nextTo h).after u v)

theorem consecutive_regions (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
    (i : Fin n) (j : Fin (D.gaps i).cuts.card) :
    D.arcRegions ⟨i,j.castSucc⟩ = D.arcRegions ⟨i,j.succ⟩ := by
  let P := (D.gaps i).order
  let a : D.Arc := ⟨i,j.castSucc⟩
  let b : D.Arc := ⟨i,j.succ⟩
  let h := D.lastHit a
  have endA : h = D.firstHit a ∨ h = D.lastHit a := Or.inr rfl
  have endB : h = D.firstHit b ∨ h = D.lastHit b := Or.inl rfl
  have interior : D.hitTime h ∈ Ioo 0 1 :=
    ⟨(P.in_interval _).1.trans_lt (P.increasing j.castSucc),
      (P.increasing j.succ).trans_le (P.in_interval _).2⟩
  exact (D.arcRegions_at_end fin a h endA).trans (((D.neighboringRegions_agree h (pages h interior) _ _)).trans
    (D.arcRegions_at_end fin b h endB).symm)

/-- The unordered pair of connected regions on the two sides is constant
along the entire parametrized crosscut, across every intervening coarse edge. -/
theorem path_regions (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
    (i : Fin n) (j : Fin ((D.gaps i).cuts.card+1)) :
    D.arcRegions ⟨i,j⟩ = D.arcRegions ⟨i,0⟩ :=
  Fin.induction rfl (fun k ih => (D.consecutive_regions fin pages i k).symm.trans ih) j

/-- The two neighbors on the first pole edge and on the second pole edge
have exactly the same set of connected-component labels. -/
theorem polar_pairing (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2) (i : Fin n) :
    let a : D.Arc := ⟨i,0⟩
    let b : D.Arc := ⟨i,Fin.last (D.gaps i).cuts.card⟩
    D.neighboringRegions (D.firstHit a) (D.endPage a (D.firstHit a) (Or.inl rfl)) =
      D.neighboringRegions (D.lastHit b) (D.endPage b (D.lastHit b) (Or.inr rfl)) := by
  dsimp only
  exact (D.arcRegions_at_end fin _ _ (Or.inl rfl)).symm.trans
    ((D.path_regions fin pages i _).symm.trans (D.arcRegions_at_end fin _ _ (Or.inr rfl)))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
