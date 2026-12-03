-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Disjoint.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, Disjoint.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Localization
public import LeanPool.HopfProblem.HomologyOfX.ThreefoldHomologyStarCoproduct
import all LeanPool.HopfProblem.HomologyOfX.ThreefoldHomologyStarCoproduct

/-!
# Relative homology of finite disjoint unions

The absolute chain decomposition uses
`LeanPool.HopfProblem.HomologyOfX.ThreefoldHomologyStarCoproduct`.
The relative decomposition below is obtained by descending the component chain
projections to the quotients defining relative homology.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Mathoverflow1973 Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

local instance : HasFiniteBiproducts (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ThreefoldHomologyStarCoproduct.homologyFiniteBiproducts

variable {ι : Type} [Fintype ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]

@[expose] def sigmaInclusion (i : ι) : C(X i, Σ i, X i) :=
  ⟨Sigma.mk i, continuous_sigmaMk⟩

/-- Singular chains split over a finite topological sum. -/
def sigmaChainsIso : (⨁ fun i => chains (X i)) ≅ chains (Σ i, X i) :=
  ThreefoldHomologyStarCoproduct.sigmaChainComplexIso X

theorem sigmaChainsIso_hom_inclusion (i : ι) :
    biproduct.ι (fun i => chains (X i)) i ≫ (sigmaChainsIso X).hom =
      chainMap (sigmaInclusion X i) :=
  ThreefoldHomologyStarCoproduct.sigmaChainComplexMap_inclusion X i

theorem sigmaChainsIso_inv_inclusion (i : ι) :
    chainMap (sigmaInclusion X i) ≫ (sigmaChainsIso X).inv =
      biproduct.ι (fun i => chains (X i)) i :=
  ThreefoldHomologyStarCoproduct.sigmaChainComplexInverse_inclusion X i

@[expose] def sigmaSubspace (U : ∀ i, Set (X i)) : Set (Σ i, X i) :=
  {s | s.2 ∈ U s.1}

/-- Taking a subspace separately in each component commutes with a topological
sum. -/
@[expose] def sigmaSubspaceHomeomorph (U : ∀ i, Set (X i)) :
    (Σ i, U i) ≃ₜ sigmaSubspace X U := by
  let e : (Σ i, U i) ≃ sigmaSubspace X U :=
    { toFun := fun s => ⟨⟨s.1, s.2.val⟩, s.2.property⟩
      invFun := fun s => ⟨s.val.1, ⟨s.val.2, s.property⟩⟩
      left_inv := fun s => by cases s; rfl
      right_inv := fun s => by cases s; rfl }
  refine e.toHomeomorphOfContinuousOpen ?_ ?_
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _
  · apply isOpenMap_sigma.mpr
    intro i
    exact (IsOpenEmbedding.sigmaMk.restrictPreimage (sigmaSubspace X U)).isOpenMap

omit [Fintype ι] in
theorem sigmaSubspace_inclusion (U : ∀ i, Set (X i)) (i : ι) :
    chainMap (sigmaInclusion (fun i => U i) i) ≫
        chainMap (sigmaSubspaceHomeomorph X U : C(Σ i, U i, sigmaSubspace X U)) ≫
          inclusion (sigmaSubspace X U) =
      inclusion (U i) ≫ chainMap (sigmaInclusion X i) := by
  rw [chainMap_comp, chainMap_comp, chainMap_comp]
  rfl

@[expose] def sigmaPairInclusion (U : ∀ i, Set (X i)) (i : ι) :
    complex (U i) ⟶ complex (sigmaSubspace X U) :=
  map (sigmaInclusion X i) (U i) (sigmaSubspace X U) (fun _ h => h)

@[expose] def sigmaChainProjection (i : ι) : chains (Σ i, X i) ⟶ chains (X i) :=
  (sigmaChainsIso X).inv ≫ biproduct.π (fun i => chains (X i)) i

theorem sigmaChainProjection_inclusion_self (i : ι) :
    chainMap (sigmaInclusion X i) ≫ sigmaChainProjection X i = 𝟙 _ := by
  rw [sigmaChainProjection, ← Category.assoc, sigmaChainsIso_inv_inclusion,
    biproduct.ι_π_self]

theorem sigmaChainProjection_inclusion_ne {i j : ι} (h : i ≠ j) :
    chainMap (sigmaInclusion X i) ≫ sigmaChainProjection X j = 0 := by
  rw [sigmaChainProjection, ← Category.assoc, sigmaChainsIso_inv_inclusion,
    biproduct.ι_π_ne _ h]

theorem sigmaChainProjection_zero (U : ∀ i, Set (X i)) (i : ι) :
    inclusion (sigmaSubspace X U) ≫ sigmaChainProjection X i ≫ projection (U i) = 0 := by
  let e := sigmaSubspaceHomeomorph X U
  let := chainMap_homeomorph_isIso e
  apply (cancel_epi (chainMap (e : C(Σ i, U i, sigmaSubspace X U)))).mp
  rw [comp_zero]
  apply (cancel_epi (sigmaChainsIso (fun j => U j)).hom).mp
  rw [comp_zero]
  apply biproduct.hom_ext'
  intro j
  rw [← Category.assoc, sigmaChainsIso_hom_inclusion, comp_zero]
  have hj := sigmaSubspace_inclusion X U j
  change chainMap (sigmaInclusion (fun j => U j) j) ≫ chainMap (e : C(_, _)) ≫
    inclusion (sigmaSubspace X U) ≫ sigmaChainProjection X i ≫ projection (U i) = 0
  have hcomp := congrArg (fun k => k ≫ sigmaChainProjection X i ≫ projection (U i)) hj
  simp only [Category.assoc] at hcomp
  rw [hcomp, ← Category.assoc (chainMap (sigmaInclusion X j))]
  by_cases h : j = i
  · subst j
    rw [sigmaChainProjection_inclusion_self, Category.id_comp]
    exact cokernel.condition _
  · rw [sigmaChainProjection_inclusion_ne X h, zero_comp, comp_zero]

/-- The projection to one component of a relative topological sum. -/
@[expose] def sigmaPairProjection (U : ∀ i, Set (X i)) (i : ι) :
    complex (sigmaSubspace X U) ⟶ complex (U i) :=
  cokernel.desc (inclusion (sigmaSubspace X U))
    (sigmaChainProjection X i ≫ projection (U i)) (sigmaChainProjection_zero X U i)

theorem sigmaPairProjection_projection (U : ∀ i, Set (X i)) (i : ι) :
    projection (sigmaSubspace X U) ≫ sigmaPairProjection X U i =
      sigmaChainProjection X i ≫ projection (U i) := cokernel.π_desc _ _ _

theorem sigmaPairProjection_inclusion_self (U : ∀ i, Set (X i)) (i : ι) :
    sigmaPairInclusion X U i ≫ sigmaPairProjection X U i = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (inclusion (U i)))).mp
  change projection (U i) ≫ _ = projection (U i) ≫ _
  rw [← Category.assoc, sigmaPairInclusion, projection_map, Category.assoc,
    sigmaPairProjection_projection, ← Category.assoc, sigmaChainProjection_inclusion_self,
    Category.id_comp, Category.comp_id]

theorem sigmaPairProjection_inclusion_ne (U : ∀ i, Set (X i)) {i j : ι} (h : i ≠ j) :
    sigmaPairInclusion X U i ≫ sigmaPairProjection X U j = 0 := by
  apply (cancel_epi (cokernel.π (inclusion (U i)))).mp
  change projection (U i) ≫ _ = projection (U i) ≫ _
  rw [← Category.assoc, sigmaPairInclusion, projection_map, Category.assoc,
    sigmaPairProjection_projection, ← Category.assoc, sigmaChainProjection_inclusion_ne X h,
    zero_comp, comp_zero]

theorem sigmaChainProjection_total :
    ∑ i, sigmaChainProjection X i ≫ chainMap (sigmaInclusion X i) = 𝟙 _ := by
  calc
    _ = ((sigmaChainsIso X).inv ≫
        (∑ i, biproduct.π (fun j => chains (X j)) i ≫
          biproduct.ι (fun j => chains (X j)) i)) ≫ (sigmaChainsIso X).hom := by
      rw [Preadditive.comp_sum, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      simp only [sigmaChainProjection, Category.assoc, sigmaChainsIso_hom_inclusion]
    _ = _ := by rw [biproduct.total, Category.comp_id, Iso.inv_hom_id]

theorem sigmaPairProjection_total (U : ∀ i, Set (X i)) :
    ∑ i, sigmaPairProjection X U i ≫ sigmaPairInclusion X U i = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (inclusion (sigmaSubspace X U)))).mp
  change projection (sigmaSubspace X U) ≫ _ = projection (sigmaSubspace X U) ≫ _
  calc
    _ = (∑ i, sigmaChainProjection X i ≫ chainMap (sigmaInclusion X i)) ≫
        projection (sigmaSubspace X U) := by
      rw [Preadditive.comp_sum, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Category.assoc, sigmaPairProjection_projection, Category.assoc,
        sigmaPairInclusion, projection_map, ← Category.assoc]
    _ = _ := by rw [sigmaChainProjection_total, Category.id_comp, Category.comp_id]

@[expose] def sigmaHomologyInclusion (U : ∀ i, Set (X i)) (i : ι) (n : ℕ) :
    homology (U i) n →ₗ[ℤ] homology (sigmaSubspace X U) n :=
  (HomologicalComplex.homologyMap (sigmaPairInclusion X U i) n).hom

@[expose] def sigmaHomologyProjection (U : ∀ i, Set (X i)) (i : ι) (n : ℕ) :
    homology (sigmaSubspace X U) n →ₗ[ℤ] homology (U i) n :=
  (HomologicalComplex.homologyMap (sigmaPairProjection X U i) n).hom

theorem sigmaHomologyProjection_inclusion_self (U : ∀ i, Set (X i)) (i : ι) (n : ℕ)
    (a : homology (U i) n) :
    sigmaHomologyProjection X U i n (sigmaHomologyInclusion X U i n a) = a := by
  have h := HomologicalComplex.homologyMap_comp
    (sigmaPairInclusion X U i) (sigmaPairProjection X U i) n
  rw [sigmaPairProjection_inclusion_self, HomologicalComplex.homologyMap_id] at h
  exact (congrArg (fun f => f.hom a) h).symm

theorem sigmaHomologyProjection_inclusion_ne (U : ∀ i, Set (X i)) {i j : ι}
    (hij : i ≠ j) (n : ℕ) (a : homology (U i) n) :
    sigmaHomologyProjection X U j n (sigmaHomologyInclusion X U i n a) = 0 := by
  have h := HomologicalComplex.homologyMap_comp
    (sigmaPairInclusion X U i) (sigmaPairProjection X U j) n
  rw [sigmaPairProjection_inclusion_ne X U hij, HomologicalComplex.homologyMap_zero] at h
  exact (congrArg (fun f => f.hom a) h).symm

/-- A relative class on a finite topological sum is the sum of its component
classes, pushed in by the component inclusions. -/
theorem sigmaHomology_decomposition (U : ∀ i, Set (X i)) (n : ℕ)
    (a : homology (sigmaSubspace X U) n) :
    ∑ i, sigmaHomologyInclusion X U i n (sigmaHomologyProjection X U i n a) = a := by
  have h := congrArg
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map)
    (sigmaPairProjection_total X U)
  rw [Functor.map_sum] at h
  change (∑ i, HomologicalComplex.homologyMap
    (sigmaPairProjection X U i ≫ sigmaPairInclusion X U i) n) =
    HomologicalComplex.homologyMap (𝟙 _) n at h
  simpa only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id,
    ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply, sigmaHomologyInclusion,
    sigmaHomologyProjection] using congrArg (fun f => f.hom a) h

/-- Relative homology of a finite topological sum splits componentwise. -/
@[expose] def sigmaHomologyEquiv (U : ∀ i, Set (X i)) (n : ℕ) :
    homology (sigmaSubspace X U) n ≃ₗ[ℤ] (∀ i, homology (U i) n) := by
  classical
  exact
    ({ toFun := fun a i => sigmaHomologyProjection X U i n a
       invFun := fun a => ∑ i, sigmaHomologyInclusion X U i n (a i)
       left_inv := sigmaHomology_decomposition X U n
       right_inv := by
         intro a
         funext i
         change sigmaHomologyProjection X U i n
           (∑ j, sigmaHomologyInclusion X U j n (a j)) = a i
         rw [map_sum, Finset.sum_eq_single i]
         · exact sigmaHomologyProjection_inclusion_self X U i n (a i)
         · intro j _ hji
           exact sigmaHomologyProjection_inclusion_ne X U hji n (a j)
         · simp
       map_add' := by intro a b; ext i; exact map_add _ _ _ } :
        homology (sigmaSubspace X U) n ≃+ (∀ i, homology (U i) n)).toIntLinearEquiv

theorem sigmaHomologyEquiv_symm_apply (U : ∀ i, Set (X i)) (n : ℕ)
    (a : ∀ i, homology (U i) n) :
    (sigmaHomologyEquiv X U n).symm a = ∑ i, sigmaHomologyInclusion X U i n (a i) := rfl

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
