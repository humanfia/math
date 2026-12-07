-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ChainsIn.lean, DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ChainSupport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.CanonicalTopology.Topology.Homology.SimplexMaps
import Mathlib.LinearAlgebra.Basis.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ChainsIn.lean ======
section


/-! # Actual singular chains carried by a prescribed subspace -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- Chains carried by A are spanned by original simplices whose actual
continuous maps have image in A. -/
def integralSingularChainsIn (n : ℕ) (A : Set X) :
    Submodule ℤ ((integralSingularChains X).X n) :=
  Submodule.span ℤ {c | ∃ σ : integralSingularSimplex n X,
    range (integralSingularSimplexEquiv n X σ) ⊆ A ∧ c = integralSimplexChain n σ}

/-- The same actual simplex factors through its original image subspace. -/
def integralSingularSimplexRestriction (n : ℕ) (A : Set X) (σ : integralSingularSimplex n X)
    (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) : integralSingularSimplex n A :=
  (integralSingularSimplexEquiv n A).symm
    ⟨fun t => ⟨integralSingularSimplexEquiv n X σ t, hσ ⟨t, rfl⟩⟩,
      (integralSingularSimplexEquiv n X σ).continuous.subtype_mk _⟩

/-- Inclusion recovers the same simplex with its exact original parameters. -/
theorem integralSingularSimplexRestriction_inclusion (n : ℕ) (A : Set X)
    (σ : integralSingularSimplex n X) (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) :
    integralSingularSimplexMap n (singularSubspaceInclusion A)
      (integralSingularSimplexRestriction n A σ hσ) = σ := by
  apply (integralSingularSimplexEquiv n X).injective
  rw [integralSingularSimplexMap_apply]
  unfold integralSingularSimplexRestriction
  rw [Equiv.apply_symm_apply]
  rfl

/-- The support description is exactly the range of the original subspace
inclusion on actual singular chains. -/
theorem integralSingularChainsIn_eq_range (n : ℕ) (A : Set X) :
    integralSingularChainsIn n A =
      LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro c ⟨σ, hσ, rfl⟩
    refine ⟨integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ), ?_⟩
    rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion]
  · have htop : Submodule.comap
        ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom
          (integralSingularChainsIn n A) = ⊤ := by
      apply top_unique
      rw [← (integralSingularChainBasis n A).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      change (integralSingularChainMap (singularSubspaceInclusion A)).f n
        (integralSingularChainBasis n A σ) ∈ integralSingularChainsIn n A
      rw [integralSingularChainBasis_apply, integralSimplexChain_map]
      apply Submodule.subset_span
      refine ⟨integralSingularSimplexMap n (singularSubspaceInclusion A) σ, ?_, rfl⟩
      rintro _ ⟨t, rfl⟩
      rw [integralSingularSimplexMap_apply]
      exact (integralSingularSimplexEquiv n A σ t).property
    rintro c ⟨b, rfl⟩
    exact show b ∈ Submodule.comap
      ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom
        (integralSingularChainsIn n A) from htop.symm ▸ Submodule.mem_top

/-- The original boundary preserves the actual carrier. -/
theorem integralSingularChainsIn_boundary (n : ℕ) (A : Set X)
    {c : (integralSingularChains X).X (n + 1)} (hc : c ∈ integralSingularChainsIn (n + 1) A) :
    (integralSingularChains X).d (n + 1) n c ∈ integralSingularChainsIn n A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  refine ⟨(integralSingularChains A).d (n + 1) n b, ?_⟩
  exact (congrArg (fun h : (integralSingularChains A).X (n + 1) ⟶
    (integralSingularChains X).X n => h b)
      ((integralSingularChainMap (singularSubspaceInclusion A)).comm (n + 1) n)).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ChainsIn.lean ======

-- ====== begin DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ChainSupport.lean ======
section


/-! # Finite support and intersections for the original singular chains -/

noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

/-- The geometric carrier submodule is the span of the corresponding
subset of the original proved singular basis. -/
theorem integralSingularChainsIn_eq_span_basis (n : ℕ) (A : Set X) :
    integralSingularChainsIn n A = Submodule.span ℤ
      (integralSingularChainBasis n X ''
        {σ | range (integralSingularSimplexEquiv n X σ) ⊆ A}) := by
  unfold integralSingularChainsIn
  congr 1
  ext c
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, integralSingularChainBasis_apply n σ⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, integralSingularChainBasis_apply n σ⟩

/-- A chain lies in A precisely when each original simplex with nonzero
integer coefficient has its actual image in A. -/
theorem integralSingularChainsIn_mem_iff (n : ℕ) (A : Set X)
    (c : (integralSingularChains X).X n) :
    c ∈ integralSingularChainsIn n A ↔
      ∀ σ : integralSingularSimplex n X, integralSingularChainRepr n X c σ ≠ 0 →
        range (integralSingularSimplexEquiv n X σ) ⊆ A := by
  rw [integralSingularChainsIn_eq_span_basis, (integralSingularChainBasis n X).mem_span_image]
  change (↑(integralSingularChainRepr n X c).support : Set _) ⊆
    {σ | range (integralSingularSimplexEquiv n X σ) ⊆ A} ↔ _
  constructor
  · intro h σ hσ
    exact h (Finsupp.mem_support_iff.mpr hσ)
  · intro h σ hσ
    exact h σ (Finsupp.mem_support_iff.mp hσ)

/-- The support description respects inclusion of actual carriers. -/
theorem integralSingularChainsIn_mono (n : ℕ) {A B : Set X} (h : A ⊆ B) :
    integralSingularChainsIn n A ≤ integralSingularChainsIn n B := by
  intro c hc
  rw [integralSingularChainsIn_mem_iff] at hc ⊢
  exact fun σ hσ => (hc σ hσ).trans h

/-- Intersections of original subspaces give intersections of their actual
singular-chain ranges, by uniqueness of the original basis coefficients. -/
theorem integralSingularChainsIn_inter (n : ℕ) (A B : Set X) :
    integralSingularChainsIn n (A ∩ B) =
      integralSingularChainsIn n A ⊓ integralSingularChainsIn n B := by
  apply le_antisymm
  · exact le_inf (integralSingularChainsIn_mono n inter_subset_left)
      (integralSingularChainsIn_mono n inter_subset_right)
  · intro c hc
    rw [integralSingularChainsIn_mem_iff]
    intro σ hσ
    exact subset_inter ((integralSingularChainsIn_mem_iff n A c).mp hc.1 σ hσ)
      ((integralSingularChainsIn_mem_iff n B c).mp hc.2 σ hσ)

/-- Every actual singular chain is carried by the whole space. -/
theorem integralSingularChainsIn_univ (n : ℕ) :
    integralSingularChainsIn n (univ : Set X) = ⊤ := by
  apply top_unique
  intro c _
  exact (integralSingularChainsIn_mem_iff n univ c).mpr (fun _ _ => subset_univ _)

/-- The empty subspace carries only the original zero chain. -/
theorem integralSingularChainsIn_empty (n : ℕ) :
    integralSingularChainsIn n (∅ : Set X) = ⊥ := by
  apply bot_unique
  intro c hc
  change c = 0
  apply (integralSingularChainRepr n X).injective
  rw [map_zero]
  apply Finsupp.ext
  intro σ
  by_contra hσ
  have h := (integralSingularChainsIn_mem_iff n ∅ c).mp hc σ hσ
  exact (range_nonempty (integralSingularSimplexEquiv n X σ)).ne_empty
    (subset_empty_iff.mp h)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/External/CanonicalTopology/Topology/Homology/ChainSupport.lean ======
