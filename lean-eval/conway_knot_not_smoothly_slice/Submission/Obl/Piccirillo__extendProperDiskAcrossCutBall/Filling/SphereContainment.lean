-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/SphereContainment.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.ShellBalls
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Coordinates

/-! Locate bounded spherical fillings in the region between the two tubes. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Topology LeanEval.KnotTheory Submission.Lib.PolyhedralTorus
open Submission.Lib.SquareTubeGeometry
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (coordinates coordinates_depth)

theorem preconnected_avoids_frontier {X : Type*} [TopologicalSpace X] {S B : Set X}
    (hc : IsPreconnected S) (ho : IsOpen B) (hd : Disjoint S (frontier B)) :
    S ⊆ B ∨ S ⊆ (closure B)ᶜ := by
  apply hc.subset_or_subset ho isClosed_closure.isOpen_compl
    (disjoint_left.mpr (fun _ hb hn => hn (subset_closure hb)))
  intro x hx
  by_cases h : x ∈ closure B
  · exact Or.inl (by
      by_contra hn
      exact disjoint_left.mp hd hx ⟨h, by simpa only [ho.interior_eq] using hn⟩)
  · exact Or.inr h

/-- A ball bounded by a surface in an outer shell stays entirely in that
shell. The inner obstacle can be any connected set containing the core. -/
theorem ball_inside_outer_shell {P B : Set R3}
    (hp : IsPreconnected P) (hc : core ⊆ P) (ho : IsOpen B)
    (hk : IsCompact (closure B)) (hb : Nonempty (closure B ≃ₜ closedBall (0 : R3) 1))
    (hf : frontier B ⊆ interior tube \ P) : closure B ⊆ interior tube \ P := by
  let : ContractibleSpace (closedBall (0 : R3) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0,mem_closedBall_self zero_le_one⟩
  let : ContractibleSpace (closure B) := hb.some.toHomotopyEquiv.contractibleSpace
  have hfront : frontier (closure B) ⊆ interior tube \ sublevel 0 := by
    intro x hx
    have h := hf (frontier_closure_subset hx)
    exact ⟨h.1,fun hx => h.2 (hc (sublevel_zero ▸ hx))⟩
  have hfill := compact_contractible_inside_shell le_rfl zero_lt_one hk hfront
  have hd : Disjoint P (frontier B) := disjoint_left.mpr fun _ hP hF => (hf hF).2 hP
  rcases preconnected_avoids_frontier hp ho hd with h | h
  · let z := coordinates.symm (⟨(1,0), by simp [Prod.norm_def]⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    have hz : z.val ∈ sublevel 0 := by
      change depth z.val ≤ 0
      rw [← coordinates_depth,show coordinates z = _ from coordinates.apply_symm_apply _]
      exact le_of_eq norm_zero
    exact False.elim ((hfill (subset_closure (h (hc (sublevel_zero ▸ hz))))).2 hz)
  · exact fun x hx => ⟨(hfill hx).1,fun hP => h hP hx⟩

/-- The carrier of a tube chart is connected, including both its boundary
and its central circle. -/
theorem chart_carrier_preconnected {D : Set R3} (p : Chart D) : IsPreconnected p.carrier := by
  let e := Submission.Lib.SolidTorusSlopes.squareParam
  let : ConnectedSpace Square := e.surjective.connectedSpace e.continuous
  let : ConnectedSpace (closedBall (0 : Plane) 1) :=
    isConnected_iff_connectedSpace.mp ((convex_closedBall (0 : Plane) 1).isConnected
      ⟨0,mem_closedBall_self zero_le_one⟩)
  let : ConnectedSpace tube := coordinates.symm.surjective.connectedSpace coordinates.symm.continuous
  let : ConnectedSpace p.carrier := p.param.surjective.connectedSpace p.param.continuous
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
