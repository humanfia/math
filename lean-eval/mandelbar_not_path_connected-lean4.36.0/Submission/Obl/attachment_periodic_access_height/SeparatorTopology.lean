import Submission.Port.RealIrreducible
import Mathlib

/-!
# A wake from a closed separator

The component of the separator complement containing the marked component has
frontier in the separator. Regularizing it by `interior ∘ closure` preserves its
closure, and therefore preserves separation from the other marked parameter.
-/

open Set Topology

namespace Submission.Obl.attachment_periodic_access_height

variable {X : Type*} [TopologicalSpace X]

/-- The extra exposure condition is exactly the frontier of the closure. -/
theorem exposed_frontier_eq (B : Set X) :
    frontier B ∩ closure (closure B)ᶜ = frontier (closure B) := by
  ext x
  simp only [frontier, closure_closure, closure_compl, mem_inter_iff, mem_sdiff,
    mem_compl_iff]
  constructor
  · rintro ⟨⟨hx, _⟩, he⟩
    exact ⟨hx, he⟩
  · rintro ⟨hx, he⟩
    exact ⟨⟨hx, fun hi => he (interior_mono subset_closure hi)⟩, he⟩

/-- Regularizing an open set preserves its closure. -/
theorem closure_regularize {V : Set X} (hV : IsOpen V) :
    closure (interior (closure V)) = closure V :=
  isClosed_closure.closure_interior_subset.antisymm
    (closure_mono hV.subset_interior_closure)

/-- Every frontier point of the regularized set is exposed. -/
theorem frontier_regularize {V : Set X} (hV : IsOpen V) :
    frontier (interior (closure V)) = frontier (closure V) := by
  simp only [frontier, closure_regularize hV, interior_interior, closure_closure]

/-- A component is closed relative to its ambient set. -/
theorem closure_component_inter_subset {U : Set X} {x : X} (hx : x ∈ U) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := by
  intro y hy
  have hconn : IsPreconnected (insert y (connectedComponentIn U x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hy.1 subset_closure)
  have hsub : insert y (connectedComponentIn U x) ⊆ U :=
    insert_subset hy.2 (connectedComponentIn_subset U x)
  exact hconn.subset_connectedComponentIn
    (mem_insert_of_mem _ (mem_connectedComponentIn hx)) hsub (mem_insert _ _)

/-- The frontier of a complementary component lies in the closed separator. -/
theorem frontier_complement_component_subset [LocallyConnectedSpace X] {C : Set X} (hC : IsClosed C)
    {x : X} (hx : x ∉ C) : frontier (connectedComponentIn Cᶜ x) ⊆ C := by
  intro y hy
  by_contra hyC
  have hyV := closure_component_inter_subset hx ⟨hy.1, hyC⟩
  exact hy.2 (by rwa [hC.isOpen_compl.connectedComponentIn.interior_eq])

/-- A different point of the separator complement stays outside the component's closure. -/
theorem notMem_closure_complement_component {C : Set X} {x y : X}
    (hx : x ∉ C) (hy : y ∉ C) (hsep : y ∉ connectedComponentIn Cᶜ x) :
    y ∉ closure (connectedComponentIn Cᶜ x) :=
  fun h => hsep (closure_component_inter_subset hx ⟨h, hy⟩)

/-- The purely topological wake construction; all parameter classification can be
restricted to the closed separator. -/
theorem regularized_wake_of_separator [LocallyConnectedSpace X] {H C : Set X} {x y : X}
    (hC : IsClosed C) (hH : IsPreconnected H) (hxH : x ∈ H)
    (hHC : Disjoint H C) (hyC : y ∉ C)
    (hsep : y ∉ connectedComponentIn Cᶜ x) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ y ∉ closure B ∧ H ⊆ B ∧
      B = interior (closure B) ∧ frontier B ⊆ C := by
  have hHU : H ⊆ Cᶜ := fun a ha => fun haC => Set.disjoint_left.mp hHC ha haC
  have hxC : x ∉ C := hHU hxH
  let V := connectedComponentIn Cᶜ x
  have hV : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hHV : H ⊆ V := hH.subset_connectedComponentIn hxH hHU
  refine ⟨interior (closure V), isOpen_interior,
    hV.subset_interior_closure (hHV hxH), ?_,
    hHV.trans hV.subset_interior_closure, ?_, ?_⟩
  · rw [closure_regularize hV]
    exact notMem_closure_complement_component hxC hyC hsep
  · exact interior_closure_idem.symm
  · rw [frontier_regularize hV]
    exact frontier_closure_subset.trans (frontier_complement_component_subset hC hxC)

end Submission.Obl.attachment_periodic_access_height
