import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Lib.CubicalNeighborhood.Cuts

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set LeanEval.KnotTheory Lib.PolyhedralRegions Lib.AffineArrangement
open Lib.CubicalNeighborhood (Cut union_frontier_cuts)

/-- An arrangement defining a polyhedral side also yields a finite collection
of cuts for its entire frontier, including lower-dimensional components. -/
theorem cuts_of_polyhedral_frontier {P : Set R3} (cut : HasCutPlanes P) : HasCutPlanes (frontier P) := by
  classical
  obtain ⟨F,hF⟩ := cut
  let T := ofForms F
  have cells := hF T (fun _ h => mem_ofForms h)
  let active (x : R3) : Finset T.forms := Finset.univ.filter (fun l : T.forms => 0 ≤ l.val x)
  let I := range (fun x : P => active x.val)
  let a (i : I) (j : T.forms) : Cut := if j ∈ i.val then j.val else 0
  have formula (x : R3) : x ∈ P ↔ ∃ i, ∀ j, 0 ≤ a i j x := by
    constructor
    · intro hx
      let i : I := ⟨active x,mem_range_self (⟨x,hx⟩ : P)⟩
      refine ⟨i,fun j => ?_⟩
      by_cases yes : 0 ≤ j.val x <;> simp [a,i,active,yes]
    · rintro ⟨i,hi⟩
      obtain ⟨y,hy⟩ := i.property
      apply cells y.val y.property
      intro l hl lv
      let j : T.forms := ⟨l,hl⟩
      have mem : j ∈ i.val := hy ▸ (by simpa [active,j] using lv : j ∈ active y.val)
      simpa [a,mem,j] using hi j
  obtain ⟨G,_,front⟩ := union_frontier_cuts a formula
  exact ⟨G,fun A sub x hx y hy => front x hx y (fun l hl => hy l (sub hl))⟩

theorem cuts_nonnegative (l : R3 →ᵃ[ℝ] ℝ) : HasCutPlanes {x | 0 ≤ l x} := by
  classical
  exact ⟨{l},fun A sub x hx y hy => hy l (sub (Finset.mem_singleton_self _)) hx⟩

theorem cuts_intersection {P Q : Set R3} (p : HasCutPlanes P) (q : HasCutPlanes Q) : HasCutPlanes (P ∩ Q) := by
  classical
  obtain ⟨F,hF⟩ := p
  obtain ⟨G,hG⟩ := q
  exact ⟨F ∪ G,fun A sub => (hF A (Finset.union_subset_iff.mp sub).1).inter (hG A (Finset.union_subset_iff.mp sub).2)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
