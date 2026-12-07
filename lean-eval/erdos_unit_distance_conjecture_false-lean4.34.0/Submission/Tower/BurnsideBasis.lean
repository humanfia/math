/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ProPGroups/BurnsideBasis.lean`.
-/

import Submission.Tower.ProPGroupsExtras
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Topology.Order
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Submission.Tower

theorem burnside_image_generates
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Q : Type) [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (φ : G →* Multiplicative Q)
    (hφsurj : Function.Surjective φ)
    (hφcont : Continuous φ)
    (S : Finset G)
    (hS : (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) :
    Subgroup.closure (φ '' (S : Set G)) =
      (⊤ : Subgroup (Multiplicative Q)) := by
  have htop : ((Subgroup.closure (S : Set G)).map φ).topologicalClosure =
      (⊤ : Subgroup (Multiplicative Q)) := by
    simpa using
      (DenseRange.topologicalClosure_map_subgroup hφcont hφsurj.denseRange hS :
        ((Subgroup.closure (S : Set G)).map φ).topologicalClosure =
          (⊤ : Subgroup (Multiplicative Q)))
  rw [MonoidHom.map_closure] at htop
  have hself : (Subgroup.closure (φ '' (S : Set G))).topologicalClosure =
      Subgroup.closure (φ '' (S : Set G)) := by
    apply le_antisymm
    · exact Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_discrete _)
    · exact Subgroup.le_topologicalClosure _
  simpa [hself] using htop

theorem burnside_span_top_of_group_generators
    (p : ℕ) (Q : Type) [AddCommGroup Q] [Module (ZMod p) Q]
    (T : Finset Q)
    (hT : Subgroup.closure (Multiplicative.ofAdd '' (T : Set Q)) =
      (⊤ : Subgroup (Multiplicative Q))) :
    Submodule.span (ZMod p) (T : Set Q) = ⊤ := by
  let A : AddSubgroup Q := AddSubgroup.closure (T : Set Q)
  have hA : A = ⊤ := by
    have hT' := congrArg Subgroup.toAddSubgroup' hT
    simpa [A, Subgroup.toAddSubgroup'_closure] using hT'
  let U : Submodule (ZMod p) Q := Submodule.span (ZMod p) (T : Set Q)
  have hTU : (T : Set Q) ⊆ U.toAddSubgroup := by
    intro x hx
    exact Submodule.subset_span hx
  have hAleU : A ≤ U.toAddSubgroup :=
    (AddSubgroup.closure_le (K := U.toAddSubgroup)).2 hTU
  have hUtop : U.toAddSubgroup = ⊤ := by
    apply top_unique
    rw [← hA]
    exact hAleU
  exact Submodule.toAddSubgroup_injective hUtop

theorem burnside_finrank_le_of_generating_finset
    (p : ℕ) [Fact p.Prime]
    (Q : Type) [AddCommGroup Q] [Module (ZMod p) Q]
    (T : Finset Q)
    (hT : Subgroup.closure (Multiplicative.ofAdd '' (T : Set Q)) =
      (⊤ : Subgroup (Multiplicative Q))) :
    Module.finrank (ZMod p) Q ≤ T.card := by
  classical
  have hspan : Submodule.span (ZMod p) (T : Set Q) = ⊤ :=
    burnside_span_top_of_group_generators p Q T hT
  have hle : Module.finrank (ZMod p)
      (Submodule.span (ZMod p) (T : Set Q)) ≤ T.card := by
    simpa [Set.finrank] using (finrank_span_finset_le_card (R := ZMod p) T)
  rw [hspan, finrank_top] at hle
  exact hle

/-- A continuous elementary-abelian quotient of rank `k` gives the lower
bound `k ≤ generatorRank G`. -/
theorem burnside_basis
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime]
    (hG : IsFinitelyGeneratedProPGroup p G)
    (k : ℕ)
    (Q : Type) [AddCommGroup Q] [Module (ZMod p) Q]
    [TopologicalSpace Q] [DiscreteTopology Q]
    (hQrank : Module.finrank (ZMod p) Q = k)
    (φ : G →* Multiplicative Q)
    (hφsurj : Function.Surjective φ)
    (hφcont : Continuous φ) :
    k ≤ generatorRank G := by
  classical
  rw [← hQrank]
  rcases generatorRank_spec hG with ⟨S, hScard, hStop⟩
  let T : Finset Q := S.image (fun g => (φ g).toAdd)
  have hTgen : Subgroup.closure (Multiplicative.ofAdd '' (T : Set Q)) =
      (⊤ : Subgroup (Multiplicative Q)) := by
    simpa [T, Finset.coe_image, Set.image_image, ofAdd_toAdd] using
      burnside_image_generates G Q φ hφsurj hφcont S hStop
  have hfin : Module.finrank (ZMod p) Q ≤ T.card :=
    burnside_finrank_le_of_generating_finset p Q T hTgen
  have hcard : T.card ≤ S.card := by
    simpa [T] using
      (Finset.card_image_le (s := S) (f := fun g => (φ g).toAdd))
  have hfin' : Module.finrank (ZMod p) Q ≤ S.card := hfin.trans hcard
  simpa [hScard] using hfin'

end Submission.Tower
