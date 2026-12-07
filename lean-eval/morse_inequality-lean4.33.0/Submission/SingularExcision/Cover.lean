import Submission.SingularExcision.ChainMap

/-!
# Barycentric subdivision subordinate to an open cover

Pullback covers and the proof that sufficiently many subdivisions of a finite singular chain lie
in the cover subcomplex.
-/

namespace Submission.SingularExcision

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

universe u v w

/-! ## Pulling covers back -/

/-- The family obtained by pulling every set in a cover back along a map. -/
def pullbackFamilyOfSets {X Y : Type*} (cov : Set (Set Y)) (f : X → Y) : Set (Set X) :=
  Set.image (fun s : Set Y ↦ f ⁻¹' s) cov

lemma pullbackFamilyOfSets_covers {X Y : Type*} (cov : Set (Set Y)) (f : X → Y)
    (hcov : ⋃₀ cov = Set.univ) : ⋃₀ (pullbackFamilyOfSets cov f) = Set.univ := by
  rw [pullbackFamilyOfSets, Set.sUnion_image, ← Set.preimage_sUnion, hcov,
    Set.preimage_univ]

lemma pullbackFamilyOfSets_isOpen {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (cov : Set (Set Y)) (hOpen : ∀ s, s ∈ cov → IsOpen s)
    (f : C(X, Y)) :
    ∀ t, t ∈ pullbackFamilyOfSets cov f → IsOpen t := by
  rintro t ⟨s, hs, rfl⟩
  exact (hOpen s hs).preimage f.continuous

lemma singularChainComplex_map_boundedBySubmodule_pullback_le
    (R : Type u) [Ring R] {X Y : TopCat.{u}}
    (cov : Set (Set Y)) (f : X ⟶ Y) (n : ℕ) :
    Submodule.map (((singularChainComplex R).map f).f n).hom
        (boundedBySubmodule R (pullbackFamilyOfSets cov f) n) ≤
      boundedBySubmodule R cov n := by
  let F := boundedBySubcomplexMap R f
    (pullbackFamilyOfSets cov f) cov
    (by
      rintro t ⟨s, hs, rfl⟩
      exact ⟨s, hs, Set.image_preimage_subset f s⟩)
  rintro _ ⟨c, hc, rfl⟩
  exact ((F.f n).hom ⟨c, hc⟩).property

private lemma eventually_barycentricSubdivisionInDeg_simplex_mem_boundedBySubmodule
    (R : Type) [CommRing R] {X : TopCat}
    (cov : Set (Set X)) (covOpen : ∀ s, s ∈ cov → IsOpen s)
    (hcov : ⋃₀ cov = Set.univ) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌)) :
    ∃ K : ℕ, ∀ k, K ≤ k →
      (((barycentricSubdivisionInDeg R n).app X).hom)^[k] (simplexToChain σ R) ∈
        boundedBySubmodule R cov n := by
  let Δ : Type := stdSimplex ℝ (Fin (n + 1))
  let σTop : C(Δ, X) :=
    X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ
  let f : TopCat.of Δ ⟶ X := TopCat.ofHom σTop
  let cov' : Set (Set Δ) := pullbackFamilyOfSets cov f
  have covOpen' : ∀ s, s ∈ cov' → IsOpen s := by
    simpa only [cov'] using pullbackFamilyOfSets_isOpen cov covOpen f.hom
  have hcov' : ⋃₀ cov' = Set.univ := by
    simpa only [cov', f] using
      (pullbackFamilyOfSets_covers cov f hcov)
  have covNonempty : cov'.Nonempty :=
    Set.Nonempty.of_sUnion_eq_univ hcov'
  obtain ⟨δ, hδpos, hδle⟩ :=
    exists_boundedDiamSubmodule_le_boundedBySubmodule
      (isCompact_stdSimplex ℝ (Fin (n + 1))) R cov'
      covOpen' hcov' covNonempty n
  let q : NNReal := (n : NNReal) / (n + 1 : NNReal)
  have hq : q < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (n : ℝ) / (n + 1) < 1
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδpos hq
  let vertices : Fin (n + 1) → stdSimplex ℝ (Fin (n + 1)) :=
    fun i ↦ stdSimplex.vertex i
  have hdiam :
      metricDiamNNReal (Set.range vertices) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    change Metric.diam (Set.range vertices) ≤ (1 : ℝ)
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    rintro x _ y _
    rw [Subtype.dist_eq]
    exact (Metric.dist_le_diam_of_mem
      (bounded_stdSimplex (Fin (n + 1))) x.property y.property).trans
        diam_stdSimplex_le
  let τId :
      (TopCat.toSSet.obj (TopCat.of Δ)).obj (Opposite.op ⦋n⦌) :=
    ((TopCat.of Δ).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm
      (singularSimplexOfVertices
        (convex_stdSimplex ℝ (Fin (n + 1))) vertices)
  let cId : ((singularChainComplex R).obj (TopCat.of Δ)).X n :=
    simplexToChain τId R
  let sdΔ : ((singularChainComplex R).obj (TopCat.of Δ)).X n →ₗ[R]
      ((singularChainComplex R).obj (TopCat.of Δ)).X n :=
    ((barycentricSubdivisionInDeg R n).app (TopCat.of Δ)).hom
  let sdX : ((singularChainComplex R).obj X).X n →ₗ[R]
      ((singularChainComplex R).obj X).X n :=
    ((barycentricSubdivisionInDeg R n).app X).hom
  let mapf : ((singularChainComplex R).obj (TopCat.of Δ)).X n →ₗ[R]
      ((singularChainComplex R).obj X).X n :=
    (((singularChainComplex R).map f).f n).hom
  have hsimplex :
      ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) τId = σ := by
    apply (X.toSSetObjEquiv (Opposite.op ⦋n⦌)).injective
    apply ContinuousMap.ext
    intro x
    have hmap :
        (X.toSSetObjEquiv (Opposite.op ⦋n⦌)
          (((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌)) τId)) x =
          f (((TopCat.of Δ).toSSetObjEquiv (Opposite.op ⦋n⦌) τId) x) := by
      dsimp [TopCat.toSSet]
      rw [CategoryTheory.Presheaf.restrictedULiftYoneda_map_app]
      rfl
    rw [hmap]
    change σTop (((TopCat.of Δ).toSSetObjEquiv
      (Opposite.op ⦋n⦌) τId) x) = σTop x
    have hτ :
        (TopCat.of Δ).toSSetObjEquiv (Opposite.op ⦋n⦌) τId =
          ContinuousMap.id Δ := by
      dsimp [τId]
      rw [Equiv.apply_symm_apply, singularSimplexOfVertices_eq_id]
    rw [hτ]
    rfl
  have hmapId : mapf cId =
      (simplexToChain σ R : ((singularChainComplex R).obj X).X n) := by
    rw [singularChainComplex_map, hsimplex]
  refine ⟨K, ?_⟩
  intro k hk
  have hqpow : q ^ k ≤ q ^ K := pow_le_pow_of_le_one bot_le (le_of_lt hq) hk
  have hradius :
      q ^ k * metricDiamNNReal (Set.range vertices) ≤ δ := by
    calc
      _ ≤ q ^ K * 1 := mul_le_mul hqpow hdiam bot_le bot_le
      _ = q ^ K := mul_one _
      _ ≤ δ := le_of_lt hK
  have hiter :=
    barycentricSubdivisionInDeg_iterate_affineSimplex_mem_boundedDiamSubmodule
      R (convex_stdSimplex ℝ (Fin (n + 1))) vertices k
  have hstandard :
      sdΔ^[k] cId ∈ boundedBySubmodule R cov' n :=
    hδle (boundedDiamSubmodule_mono R _ _ hradius n hiter.1)
  have hmapped :
      mapf (sdΔ^[k] cId) ∈ boundedBySubmodule R cov n := by
    apply singularChainComplex_map_boundedBySubmodule_pullback_le R cov f n
    exact Submodule.mem_map_of_mem hstandard
  have hnat :=
    barycentricSubdivisionInDeg_iterate_naturality R f n k cId
  change sdX^[k] (mapf cId) = mapf (sdΔ^[k] cId) at hnat
  rw [hmapId] at hnat
  rw [← hnat] at hmapped
  exact hmapped

lemma exists_barycentricSubdivisionInDeg_iterate_mem_boundedBySubmodule
    (R : Type) [CommRing R] {X : TopCat}
    (cov : Set (Set X)) (covOpen : ∀ s, s ∈ cov → IsOpen s)
    (hcov : ⋃₀ cov = Set.univ) (n : ℕ)
    (C : ((singularChainComplex R).obj X).X n) :
    ∃ k : ℕ,
      (((barycentricSubdivisionInDeg R n).app X).hom)^[k] C ∈
        boundedBySubmodule R cov n := by
  let sd :
      ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) →₀ R) →ₗ[R]
        ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) →₀ R) :=
    ((barycentricSubdivisionInDeg R n).app X).hom
  let B : Submodule R
      ((TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) →₀ R) :=
    boundedBySubmodule R cov n
  change ∃ k : ℕ, sd^[k] C ∈ B
  have hstrong :
      ∀ c : (TopCat.toSSet.obj X).obj (Opposite.op ⦋n⦌) →₀ R,
        ∃ K : ℕ, ∀ k, K ≤ k →
          sd^[k] c ∈ B := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero =>
        refine ⟨0, ?_⟩
        intro k _
        rw [← Module.End.pow_apply]
        simp
    | add c₁ c₂ hc₁ hc₂ =>
        obtain ⟨K₁, hK₁⟩ := hc₁
        obtain ⟨K₂, hK₂⟩ := hc₂
        refine ⟨K₁ + K₂, ?_⟩
        intro k hk
        have hk₁ : K₁ ≤ k := (Nat.le_add_right K₁ K₂).trans hk
        have hk₂ : K₂ ≤ k := (Nat.le_add_left K₂ K₁).trans hk
        rw [← Module.End.pow_apply, map_add, Module.End.pow_apply, Module.End.pow_apply]
        exact B.add_mem (hK₁ k hk₁) (hK₂ k hk₂)
    | single σ a =>
        obtain ⟨K, hK⟩ :=
          eventually_barycentricSubdivisionInDeg_simplex_mem_boundedBySubmodule
            R cov covOpen hcov n σ
        refine ⟨K, ?_⟩
        intro k hk
        have hs :
            Finsupp.single σ a =
              a • Finsupp.single σ (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [← Module.End.pow_apply, hs, map_smul, Module.End.pow_apply]
        exact B.smul_mem a (hK k hk)
  obtain ⟨K, hK⟩ := hstrong C
  exact ⟨K, hK K le_rfl⟩

end

end Submission.SingularExcision
