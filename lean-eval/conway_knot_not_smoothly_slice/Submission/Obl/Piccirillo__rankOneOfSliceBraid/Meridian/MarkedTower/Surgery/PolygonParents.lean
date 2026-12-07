-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PolygonParents.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PolygonParents.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PolygonParents.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PolygonNesting
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.CapAttachments

/-! The inclusion tree of the actual disjoint polygonal circles in a planar disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

noncomputable section

structure NestedPolygons (I : Type*) where
  polygon : Option I → PolygonalCircle
  within : ∀ i, (polygon (some i)).closedRegion ⊆ interior (polygon none).closedRegion
  apart : ∀ i j : I, i ≠ j → Disjoint (polygon (some i)).carrier (polygon (some j)).carrier

namespace NestedPolygons

variable {I : Type*} (J : NestedPolygons I)

abbrev cap (v : Option I) := (J.polygon v).closedRegion
abbrev rim (v : Option I) := (J.polygon v).carrier

theorem rim_in_cap (v : Option I) : J.rim v ⊆ J.cap v := by
  change (J.polygon v).carrier ⊆ (J.polygon v).closedRegion
  rw [← (J.polygon v).frontier_closedRegion]
  exact (J.polygon v).isCompact_closedRegion.isClosed.frontier_subset

theorem nonempty_cap (v : Option I) : (J.cap v).Nonempty :=
  ⟨_,J.rim_in_cap v ((J.polygon v).vertex_mem_carrier 0)⟩

theorem not_deep (v : Option I) : ¬ J.cap v ⊆ interior (J.cap v) := by
  let x := (J.polygon v).vertex 0
  have rim : x ∈ J.rim v := (J.polygon v).vertex_mem_carrier 0
  have atRim : x ∈ frontier (J.cap v) := by rwa [(J.polygon v).frontier_closedRegion]
  exact fun h => atRim.2 (h (J.rim_in_cap v rim))

theorem compare {u v : Option I} (different : u ≠ v) :
    J.cap u ⊆ interior (J.cap v) ∨ J.cap v ⊆ interior (J.cap u) ∨ Disjoint (J.cap u) (J.cap v) := by
  cases u with
  | none =>
    cases v with
    | none => exact (different rfl).elim
    | some j => exact Or.inr (Or.inl (J.within j))
  | some i =>
    cases v with
    | none => exact Or.inl (J.within i)
    | some j => exact polygon_cap_trichotomy _ _ (J.apart i j fun e => different (congrArg some e))

theorem deep_of_subset {u v : Option I} (different : u ≠ v) (inc : J.cap u ⊆ J.cap v) :
    J.cap u ⊆ interior (J.cap v) := by
  rcases J.compare different with h|h|h
  · exact h
  · exact (J.not_deep u (inc.trans h)).elim
  · obtain ⟨x,hx⟩ := J.nonempty_cap u
    exact (disjoint_left.mp h hx (inc hx)).elim

structure Parents where
  parent : I → Option I
  inside : ∀ i, J.cap (some i) ⊆ interior (J.cap (parent i))
  least : ∀ i v, J.cap (some i) ⊆ interior (J.cap v) → J.cap (parent i) ⊆ J.cap v

/-- Each inner disk has a least strictly containing disk, including the
original outer disk as a possible parent. -/
theorem has_parents [Finite I] : Nonempty J.Parents := by
  classical
  have find (i : I) : ∃ v, J.cap (some i) ⊆ interior (J.cap v) ∧
      ∀ w, J.cap (some i) ⊆ interior (J.cap w) → J.cap v ⊆ J.cap w := by
    let S := {v : Option I | J.cap (some i) ⊆ interior (J.cap v)}
    obtain ⟨v,mem,minimal⟩ := Set.Finite.exists_minimalFor J.cap S (Set.toFinite S) ⟨none,J.within i⟩
    refine ⟨v,mem,fun w hw => ?_⟩
    by_cases eq : v = w
    · exact eq ▸ Subset.rfl
    rcases J.compare eq with h|h|h
    · exact h.trans interior_subset
    · exact minimal hw (h.trans interior_subset)
    · obtain ⟨x,hx⟩ := J.nonempty_cap (some i)
      exact (disjoint_left.mp h (interior_subset (mem hx)) (interior_subset (hw hx))).elim
  choose parent inside least using find
  exact ⟨⟨parent,inside,least⟩⟩

namespace Parents

variable {J} (N : J.Parents)

theorem siblings (i j : I) (eq : N.parent i = N.parent j) (ne : i ≠ j) :
    Disjoint (J.cap (some i)) (J.cap (some j)) := by
  rcases J.compare (fun h : some i = some j => ne (Option.some.inj h)) with h|h|h
  · exact (J.not_deep (some j) ((N.inside j).trans (interior_mono (show J.cap (N.parent j) ⊆ J.cap (some j) by rw [← eq]; exact N.least i _ h)))).elim
  · exact (J.not_deep (some i) ((N.inside i).trans (interior_mono (show J.cap (N.parent i) ⊆ J.cap (some i) by rw [eq]; exact N.least j _ h)))).elim
  · exact h

/-- A smaller cap lies inside a direct child of every strictly enclosing cap.
This also detects precisely which regions can meet along a cuff. -/
theorem covering_child [Finite I] (i : I) (v : Option I) (sub : J.cap (some i) ⊆ interior (J.cap v)) :
    ∃ k : I, N.parent k = v ∧ J.cap (some i) ⊆ J.cap (some k) := by
  classical
  let S := {k : I | J.cap (some i) ⊆ J.cap (some k) ∧ J.cap (some k) ⊆ interior (J.cap v)}
  obtain ⟨k,mem,maximal⟩ := Set.Finite.exists_maximalFor (fun k => J.cap (some k)) S (Set.toFinite S)
    ⟨i,Subset.rfl,sub⟩
  refine ⟨k,?_,mem.1⟩
  by_contra ne
  have below := J.deep_of_subset ne (N.least k v mem.2)
  have noRoot : N.parent k ≠ none := by
    intro eq
    rw [eq] at below
    cases v with
    | none => exact J.not_deep none below
    | some j => exact J.not_deep none (below.trans (interior_subset.trans (J.within j)))
  obtain ⟨p,ep⟩ := Option.ne_none_iff_exists'.mp noRoot
  have kp : J.cap (some k) ⊆ interior (J.cap (some p)) := ep ▸ N.inside k
  have pmem : p ∈ S := ⟨mem.1.trans (kp.trans interior_subset),ep ▸ below⟩
  exact J.not_deep (some p) ((maximal pmem (kp.trans interior_subset)).trans kp)

end Parents
end NestedPolygons

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
