-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/FrontierCover.lean, DifferentialGeometry/Topology/Connected/CompactRegion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Fin.Basic
import Submission.DG.Topology.Connected.Frontier
import Mathlib.Topology.Compactness.Compact

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/FrontierCover.lean ======
section


open Set

namespace DifferentialGeometry.Topology

theorem subset_of_frontier_subset_of_closure_interior_eq
    {X : Type*} [TopologicalSpace X] {W U : Set X}
    (hU : IsClosed U) (hW : closure (interior W) = W)
    (hcW : IsPreconnected (interior W)) (hfrontier : frontier U ⊆ frontier W)
    (hmeet : (interior W ∩ interior U).Nonempty) : W ⊆ U := by
  have hdisj : Disjoint (interior W) (frontier U) :=
    disjoint_interior_frontier.mono_right hfrontier
  have hsubset := subset_interior_of_isPreconnected_of_disjoint_frontier hcW hdisj hmeet
  rw [← hW]
  exact (closure_mono (hsubset.trans interior_subset)).trans_eq hU.closure_eq

theorem subset_iUnion_of_frontier_sections
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    (A : Fin n → Set X) (S : Fin (n + 1) → Set X) {W : Set X}
    (hA : ∀ i, IsClosed (A i))
    (hsections : ∀ i, frontier (A i) ⊆ S i.castSucc ∪ S i.succ)
    (hinternal : ∀ j, j ≠ 0 → j ≠ Fin.last n → S j ⊆ interior (⋃ i, A i))
    (hfirst : S 0 ⊆ frontier W) (hlast : S (Fin.last n) ⊆ frontier W)
    (hW : closure (interior W) = W) (hcW : IsPreconnected (interior W))
    (hmeet : (interior W ∩ interior (⋃ i, A i)).Nonempty) : W ⊆ ⋃ i, A i := by
  have hclosed : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite hA
  apply subset_of_frontier_subset_of_closure_interior_eq hclosed hW hcW _ hmeet
  intro x hx
  have hsection (j : Fin (n + 1)) (hj : x ∈ S j) : x ∈ frontier W := by
    by_cases hzero : j = 0
    · exact hfirst (hzero ▸ hj)
    by_cases hlast' : j = Fin.last n
    · exact hlast (hlast' ▸ hj)
    exact False.elim (hx.2 (hinternal j hzero hlast' hj))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hclosed.frontier_subset hx)
  have hfi : x ∈ frontier (A i) := by
    refine ⟨subset_closure hi, ?_⟩
    intro hint
    exact hx.2 (interior_mono (subset_iUnion A i) hint)
  exact (hsections i hfi).elim (hsection i.castSucc) (hsection i.succ)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/FrontierCover.lean ======

-- ====== begin DifferentialGeometry/Topology/Connected/CompactRegion.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] [NoncompactSpace X]

theorem subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hconn : IsPreconnected Bᶜ) (hfront : frontier A ⊆ B) : A ⊆ B := by
  intro x hxA
  by_contra hxB
  have hxint : x ∈ interior A := (mem_interior_iff_notMem_frontier hxA).mpr
    (fun hx => hxB (hfront hx))
  have hsub : Bᶜ ⊆ interior A :=
    subset_interior_of_isPreconnected_of_disjoint_frontier hconn
      (disjoint_compl_left.mono_right hfront) ⟨x, hxB, hxint⟩
  apply (hA.union hB).ne_univ
  apply eq_univ_of_forall
  intro y
  by_cases hy : y ∈ B
  · exact Or.inr hy
  · exact Or.inl (interior_subset (hsub hy))

variable [T2Space X]

theorem eq_of_isCompact_of_frontier_eq
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hAreg : closure (interior A) = A) (hBreg : closure (interior B) = B)
    (hBint : IsPreconnected (interior B)) (hBext : IsPreconnected Bᶜ)
    (hne : A.Nonempty) (hfront : frontier A = frontier B) : A = B := by
  have hAB : A ⊆ B := subset_of_isCompact_of_frontier_subset_of_isPreconnected_compl
    hA hB hBext (hfront.subset.trans hB.isClosed.frontier_subset)
  have hAint : (interior A).Nonempty := by
    by_contra h
    have hempty := not_nonempty_iff_eq_empty.mp h
    rw [hempty, closure_empty] at hAreg
    exact hne.ne_empty hAreg.symm
  obtain ⟨x, hx⟩ := hAint
  exact Subset.antisymm hAB
    (subset_of_frontier_subset_of_closure_interior_eq hA.isClosed hBreg hBint
      hfront.subset ⟨x, interior_mono hAB hx, hx⟩)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/CompactRegion.lean ======
