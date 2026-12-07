import Submission.SingularExcision.Cover
import Submission.SingularExcision.Homotopy
import Submission.SingularExcision.PseudoProjection

/-!
# The cover subcomplex is quasi-isomorphic to singular chains

This file proves that the subcomplex of singular chains subordinate to an open cover computes the
same homology as the full singular chain complex.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u

lemma barycentricSubdivisionInDeg_boundedBySubmodule
    (R : Type u) [CommRing R] {X : TopCat.{u}}
    (cov : Set (Set X)) (n : ℕ) :
    Submodule.map
        (((barycentricSubdivisionInDeg R n).app X).hom)
        (boundedBySubmodule R cov n) ≤
      boundedBySubmodule R cov n := by
  let sd : ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj X).X n :=
    ((barycentricSubdivisionInDeg R n).app X).hom
  change Submodule.map sd (boundedBySubmodule R cov n) ≤
    boundedBySubmodule R cov n
  rw [boundedBySubmodule, spannedBySat]
  refine (Submodule.map_span_le sd _ _).mpr ?_
  rintro _ ⟨σ, hσ, rfl⟩
  rcases hσ with ⟨s, hs, hσs⟩
  have hsimplex :
      simplexToChain σ R ∈ subsetSubmodule R X s n := by
    rw [subsetSubmodule, boundedBySubmodule, spannedBySat]
    refine Submodule.subset_span ?_
    rw [← singularChainComplexBasis_apply]
    exact ⟨σ, ⟨s, Set.mem_singleton s, hσs⟩, rfl⟩
  have hsubdivided :
      ((barycentricSubdivisionInDeg R n).app X).hom
          (simplexToChain σ R) ∈ subsetSubmodule R X s n :=
    barycentricSubdivisionInDeg_subsetSubmodule R s n
      (Submodule.mem_map_of_mem hsimplex)
  exact subsetSubmodule_le_boundedBySubmodule R cov s hs n
    hsubdivided

lemma barycentricSubdivisionHomotopy_simplex_mem_boundedBySubmodule
    (R : Type u) [CommRing R] {X : TopCat.{u}}
    (cov : Set (Set X)) (n : ℕ) (s : Set X) (hs : s ∈ cov)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌))
    (hσ : Set.range (Submission.legacyObjEquiv X (Opposite.op ⦋n⦌) σ) ⊆ s) :
    (((barycentricSubdivisionHomotopicId R X).hom n (n + 1)).hom
        (simplexToChain σ R)) ∈
      boundedBySubmodule R cov (n + 1) := by
  rw [barycentricSubdivisionHomotopy_apply_simplex]
  let S := SimplexCategory.toTop.obj ⦋n⦌
  let p : S ⟶ X := singularSimplexTopMap σ
  let c : ((singularChainComplex R).obj S).X (n + 1) :=
    (((barycentricSubdivisionHomotopicId R S).hom n (n + 1)).hom
      (simplexToChain (standardSimplexIdentity n) R))
  let cov' : Set (Set S) := pullbackFamilyOfSets cov p
  have huniv : (Set.univ : Set S) ∈ cov' := by
    refine ⟨s, hs, ?_⟩
    apply Set.eq_univ_of_forall
    intro x
    change p x ∈ s
    apply hσ
    refine ⟨(Submission.simplexHomeo _).symm x.down, ?_⟩
    rw [Submission.legacyObjEquiv_apply, Homeomorph.apply_symm_apply]
    rfl
  have hc : c ∈ boundedBySubmodule R cov' (n + 1) := by
    apply subsetSubmodule_le_boundedBySubmodule
      R cov' Set.univ huniv (n + 1)
    rw [subsetSubmodule_univ]
    exact Submodule.mem_top
  apply singularChainComplex_map_boundedBySubmodule_pullback_le R cov p (n + 1)
  exact Submodule.mem_map_of_mem hc

lemma barycentricSubdivisionHomotopy_boundedBySubmodule
    (R : Type u) [CommRing R] {X : TopCat.{u}}
    (cov : Set (Set X)) (i j : ℕ) :
    Submodule.map
        (((barycentricSubdivisionHomotopicId R X).hom i j).hom)
        (boundedBySubmodule R cov i) ≤
      boundedBySubmodule R cov j := by
  by_cases hij : i + 1 = j
  · subst j
    let hlin : ((singularChainComplex R).obj X).X i →ₗ[R]
        ((singularChainComplex R).obj X).X (i + 1) :=
      ((barycentricSubdivisionHomotopicId R X).hom i (i + 1)).hom
    rw [boundedBySubmodule, boundedBySubmodule,
      spannedBySat, spannedBySat]
    refine (Submodule.map_span_le hlin _ _).mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rcases hσ with ⟨s, hs, hσs⟩
    exact barycentricSubdivisionHomotopy_simplex_mem_boundedBySubmodule
      R cov i s hs σ hσs
  · have hrel : ¬(ComplexShape.down ℕ).Rel j i := by
      rw [ComplexShape.down_Rel]
      omega
    rw [(barycentricSubdivisionHomotopicId R X).zero i j hrel]
    change Submodule.map
      (0 : ((singularChainComplex R).obj X).X i →ₗ[R]
        ((singularChainComplex R).obj X).X j)
      (boundedBySubmodule R cov i) ≤ boundedBySubmodule R cov j
    rw [Submodule.map_zero]
    exact bot_le

def boundedBySubcomplexInclusion
    (R : Type u) [Ring R] {X : TopCat.{u}} (cov : Set (Set X)) :
    boundedBySubcomplex R cov ⟶ (singularChainComplex R).obj X :=
  ModuleCat.subcomplexOfCompatibleSubmodulesInclusion
    ((singularChainComplex R).obj X)
    (fun n ↦ boundedBySubmodule R cov n)
    (fun i j _ ↦ boundedBySubcomplex_compat R cov i j)

lemma boundedBySubcomplexInclusion_quasiIso_of_openCover
    (R : Type) [CommRing R] {X : TopCat}
    (cov : Set (Set X)) (covOpen : ∀ s, s ∈ cov → IsOpen s)
    (hcov : ⋃₀ cov = Set.univ) :
    QuasiIso (boundedBySubcomplexInclusion R cov) := by
  apply subcomplexOfCompatibleSubmodulesInclusion_quasiIso_of_pseudoProjection
    ((singularChainComplex R).obj X)
    (fun n ↦ boundedBySubmodule R cov n)
    (fun i j _ ↦ boundedBySubcomplex_compat R cov i j)
    ((barycentricSubdivision R).app X)
    (barycentricSubdivisionHomotopicId R X)
  · intro i x
    change ∃ k,
      (((barycentricSubdivisionInDeg R i).app X).hom)^[k] x ∈
        boundedBySubmodule R cov i
    exact exists_barycentricSubdivisionInDeg_iterate_mem_boundedBySubmodule
      R cov covOpen hcov i x
  · intro i
    exact barycentricSubdivisionInDeg_boundedBySubmodule R cov i
  · intro i j
    exact barycentricSubdivisionHomotopy_boundedBySubmodule
      R cov i j

end

end Submission.SingularExcision
