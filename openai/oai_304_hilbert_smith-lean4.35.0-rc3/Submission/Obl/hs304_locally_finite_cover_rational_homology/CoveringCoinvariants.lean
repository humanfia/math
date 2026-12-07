-- Adapted from this LOT tree, obligation o073, session x0244, commit ebbcb31,
-- Submission/Obl/hs304_acyclic_simply_connected_map_fiber_torsion/CoveringCoinvariants.lean.
-- These helpers had not been accepted into lib when adapted.
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.ContinuousMap.Algebra
import Submission.Obl.hs304_locally_finite_cover_rational_homology.PermutationCoinvariants

set_option autoImplicit false

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology
namespace CoveringCoinvariants

noncomputable section

variable {E B A : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace A]
  (p : C(E, B)) (cov : IsCoveringMap p)

include cov

/-- The deck group of a simply connected locally path-connected covering space acts
transitively on every fiber. -/
theorem exists_deck [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (e e' : E) (he : p e = p e') : ∃ g : deck (p : E → B), g • e = e' := by
  obtain ⟨F, ⟨hF, hpF⟩, -⟩ := cov.existsUnique_continuousMap_lifts p e e' he.symm
  obtain ⟨G, ⟨hG, hpG⟩, -⟩ := cov.existsUnique_continuousMap_lifts p e' e he
  have hGF : (G : E → E) ∘ F = id := by
    refine cov.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ e ?_
    · ext a
      exact (congrFun hpG (F a)).trans (congrFun hpF a)
    · change G (F e) = e
      rw [hF, hG]
  have hFG : (F : E → E) ∘ G = id := by
    refine cov.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ e' ?_
    · ext a
      exact (congrFun hpF (G a)).trans (congrFun hpG a)
    · change F (G e') = e'
      rw [hG, hF]
  let H : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := congrFun hGF
      right_inv := congrFun hFG
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨⟨H, hpF⟩, hF⟩

/-- A deck transformation of a connected covering is determined by one point. -/
theorem deck_eq_of_apply_eq [PreconnectedSpace E] (g h : deck (p : E → B))
    (e : E) (he : g • e = h • e) : g = h := by
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (cov.eq_of_comp_eq (g : E ≃ₜ E).continuous (h : E ≃ₜ E).continuous
    ((deck.comp_eq g).trans (deck.comp_eq h).symm) e he)

omit cov in
/-- Projection of maps is invariant under pointwise deck transformations. -/
theorem project_invariant (g : deck (p : E → B)) (f : C(A, E)) :
    p.comp (g • f) = p.comp f := by
  ext a
  exact deck.proj_smul g (f a)

/-- Maps from a simply connected locally path-connected domain lift through any
surjective covering map. -/
theorem project_surjective [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hs : Function.Surjective p) : Function.Surjective (p.comp : C(A, E) → C(A, B)) := by
  intro f
  let a : A := Classical.choice inferInstance
  obtain ⟨e, he⟩ := hs (f a)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts f a e he
  exact ⟨F, ContinuousMap.coe_injective hF⟩

/-- Two maps into a simply connected covering space with the same projection
differ by one deck transformation. -/
theorem project_fiber_orbit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [ConnectedSpace A] (f f' : C(A, E)) (h : p.comp f = p.comp f') :
    ∃ g : deck (p : E → B), g • f = f' := by
  let a : A := Classical.choice inferInstance
  obtain ⟨g, hg⟩ := exists_deck p cov (f a) (f' a) (ContinuousMap.congr_fun h a)
  refine ⟨g, ContinuousMap.coe_injective ?_⟩
  refine cov.eq_of_comp_eq (g • f).continuous f'.continuous ?_ a ?_
  · ext x
    exact (deck.proj_smul g (f x)).trans (ContinuousMap.congr_fun h x)
  · exact hg

open Representation
open PermutationCoinvariants

/-- Free coefficients on maps downstairs are the deck coinvariants of free
coefficients on maps upstairs. In particular this applies to singular simplices. -/
def mapsEquivalence [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hs : Function.Surjective p) (k : Type*) [CommRing k] :
    Coinvariants (permutation k (deck (p : E → B)) C(A, E)) ≃ₗ[k] (C(A, B) →₀ k) :=
  equivalence (p.comp : C(A, E) → C(A, B)) (project_invariant p)
    (project_surjective p cov hs) (project_fiber_orbit p cov)

@[simp] theorem mapsEquivalence_mk_single
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hs : Function.Surjective p) (k : Type*) [CommRing k] (f : C(A, E)) (r : k) :
    mapsEquivalence p cov hs k
      (Coinvariants.mk (permutation k (deck (p : E → B)) C(A, E)) (Finsupp.single f r)) =
      Finsupp.single (p.comp f) r :=
  equivalence_mk_single _ _ _ _ f r

variable {A' : Type*} [TopologicalSpace A']

omit cov in
/-- Precomposition is equivariant for the pointwise deck action. -/
theorem precomp_equivariant (u : C(A', A)) (g : deck (p : E → B)) (f : C(A, E)) :
    (g • f).comp u = g • f.comp u := rfl

/-- The deck coinvariant equivalence is natural under precomposition, hence
commutes with all faces and degeneracies of singular simplices. -/
theorem mapsEquivalence_natural
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    [SimplyConnectedSpace A'] [LocallyPathConnectedSpace A']
    (hs : Function.Surjective p) (k : Type*) [CommRing k] (u : C(A', A)) :
    (mapsEquivalence p cov hs k (A := A')).toLinearMap ∘ₗ
        Coinvariants.map _ _ (PermutationCoinvariants.map
          (fun f : C(A, E) => f.comp u) (precomp_equivariant p u)) =
      Finsupp.lmapDomain k k (fun f : C(A, B) => f.comp u) ∘ₗ
        (mapsEquivalence p cov hs k (A := A)).toLinearMap := by
  apply Coinvariants.hom_ext
  apply Finsupp.lhom_ext
  intro f r
  simp

end

end CoveringCoinvariants
end Submission.Obl.hs304_locally_finite_cover_rational_homology
