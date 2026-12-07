-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ParallelRegions.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CornerRegions

open Set Geometry LeanEval.KnotTheory Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh vertex_of_face)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts

variable {K : Mesh} {n : ℕ} (D : SurfaceCuts K n)

theorem pole_labels (fin : K.faces.Finite)
    (pages : ∀ h : D.Hit, D.hitTime h ∈ Ioo 0 1 → Nat.card (D.hitEdge h).Page = 2)
    (L : D.PolarGaps false) (i : Fin n) (j : Fin ((D.gaps i).cuts.card+1)) :
    D.arcRegions ⟨i,j⟩ = {L.label i.castSucc,L.label i.succ} :=
  (D.path_regions fin pages i j).trans ((D.arcRegions_at_end fin ⟨i,0⟩ _ (Or.inl rfl)).trans
    (L.pole_neighbors i))

theorem PolarGaps.corner_of_extreme {D : SurfaceCuts K n} {b : Bool} (S : D.PolarGaps b)
    (j : Fin (n+1)) (endpt : j = 0 ∨ j = Fin.last n) :
    S.label j ∈ range D.cornerRegion := by
  obtain ⟨x,vertex,hit⟩ := S.corner j endpt
  exact D.vertex_region (vertex_of_face S.edge.property.1 vertex)
    (D.rim_sub_body (D.seamTile S.edge (S.gaps j) S.page) (D.closedSeam_on_tile _ _ _ hit))

/-- A tree component incident to exactly one gap on each side, bounded by
the same two consecutive paths. -/
structure ParallelRegion (L : D.PolarGaps false) (R : D.PolarGaps true) where
  component : D.Region
  tree : component.toSimpleGraph.IsTree
  free : component ∉ range D.cornerRegion
  low : Fin n
  high : Fin n
  next : low.succ = high.castSucc
  left : ∀ j, L.label j = component ↔ j = low.succ
  right : ∀ j, R.label j = component ↔ j = low.succ

theorem parallel_region (fin : K.faces.Finite)
    (pages : ∀ a : D.Hit, D.hitTime a ∈ Ioo 0 1 ↔ Nat.card (D.hitEdge a).Page = 2)
    (L : D.PolarGaps false) (R : D.PolarGaps true)
    (many : 2*(Nat.card (TwoPage K) + 3*Nat.card (CoarseTriangle K))+2 < n) :
    Nonempty (D.ParallelRegion L R) := by
  let left (k : ℕ) := if hk : k ≤ n then L.label ⟨k,by omega⟩ else L.label 0
  let right (k : ℕ) := if hk : k ≤ n then R.label ⟨k,by omega⟩ else R.label 0
  have left_eq (k : Fin (n+1)) : left k.val = L.label k := dite_eq_left (Nat.le_of_lt_succ k.isLt)
  have right_eq (k : Fin (n+1)) : right k.val = R.label k := dite_eq_left (Nat.le_of_lt_succ k.isLt)
  have ips := fun h => (pages h).mp
  have seen : ∀ r ∈ D.good fin, ∃ k ≤ n, left k = r := by
    intro r gr
    obtain ⟨⟨i,j⟩,hit⟩ := D.good_touches ((D.mem_good fin).mp gr).2
    rw [D.pole_labels fin ips L] at hit
    rcases hit with eq | eq
    · exact ⟨i.castSucc.val,Nat.le_of_lt_succ i.castSucc.isLt,(left_eq i.castSucc).trans eq.symm⟩
    · exact ⟨i.succ.val,Nat.le_of_lt_succ i.succ.isLt,(left_eq i.succ).trans eq.symm⟩
  have extreme {b : Bool} (S : D.PolarGaps b) (k : Fin (n+1)) (endpt : k = 0 ∨ k = Fin.last n) :
      S.label k ∉ D.good fin :=
    fun mem => ((D.mem_good fin).mp mem).2 (S.corner_of_extreme k endpt)
  have ends : left 0 ∉ D.good fin ∧ left n ∉ D.good fin ∧ right 0 ∉ D.good fin ∧ right n ∉ D.good fin := by
    exact ⟨(left_eq 0).symm ▸ extreme L 0 (Or.inl rfl),
      (left_eq (Fin.last n)).symm ▸ extreme L _ (Or.inr rfl),
      (right_eq 0).symm ▸ extreme R 0 (Or.inl rfl),
      (right_eq (Fin.last n)).symm ▸ extreme R _ (Or.inr rfl)⟩
  have pairing (k : ℕ) (hk : k < n) (r : D.Region) : (left k = r ∨ left (k+1) = r) ↔
      (right k = r ∨ right (k+1) = r) := by
    let i : Fin n := ⟨k,hk⟩
    have eq := (L.pole_neighbors i).symm.trans ((D.polar_pairing fin ips i).trans (R.pole_neighbors i))
    have mem : (r = L.label i.castSucc ∨ r = L.label i.succ) ↔
        (r = R.label i.castSucc ∨ r = R.label i.succ) := Set.ext_iff.mp eq r
    change (left i.castSucc.val = r ∨ left i.succ.val = r) ↔ (right i.castSucc.val = r ∨ right i.succ.val = r)
    rw [left_eq,left_eq,right_eq,right_eq]
    exact (or_congr eq_comm eq_comm).trans (mem.trans (or_congr eq_comm eq_comm))
  obtain ⟨r,good,j,positive,lt,atLeft,atRight⟩ := two_polar_intervals left right (D.good fin) n seen ends
    pairing (D.good_count fin pages many)
  let lo : Fin n := ⟨j-1,by omega⟩
  let hi : Fin n := ⟨j,lt⟩
  have through : lo.succ.val = j := show j-1+1 = j by omega
  refine ⟨⟨r,((D.mem_good fin).mp good).1,((D.mem_good fin).mp good).2,lo,hi,Fin.ext through,?_,?_⟩⟩
  · intro k
    rw [← left_eq k,atLeft k (Nat.le_of_lt_succ k.isLt),← through,Fin.ext_iff]
  · intro k
    rw [← right_eq k,atRight k (Nat.le_of_lt_succ k.isLt),← through,Fin.ext_iff]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SurfaceCuts
