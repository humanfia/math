import Submission.Obl.hs304_dress_row_homology_chains.Dress
import Submission.Obl.hs304_dress_row_homology_chains.Collapse

/- Adapted from this LOT tree, obligation o099, session x0350, commit f9bc01a,
   Submission/Obl/hs304_mapping_path_dress_bicomplex/Rows.lean. The model comparison in Dress.lean
   also credits x0397, commit 366431d. These helpers were shared before
   gate acceptance and are checked as part of this obligation. -/

/-! The flipped iterated homology of the Dress double complex. -/

noncomputable section

open CategoryTheory AlgebraicTopology Convexity
open scoped Simplicial

namespace Submission.Obl.hs304_dress_row_homology_chains

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
variable (π : C(E, X))

/-- Precomposition transports homotopies to fiberwise mapping spaces. -/
def fiberwisePrecompHomotopy {K : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    {g h : C(K, K)} (H : g.Homotopy h) :
    (fiberwisePrecomp π g).Homotopy (fiberwisePrecomp π h) where
  toFun z := ⟨(z.2.1.1, z.2.1.2.comp (H.toContinuousMap.curry z.1)),
    fun t => z.2.2 (H (z.1, t))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).compCM
        (H.toContinuousMap.curry.continuous.comp continuous_fst)
  map_zero_left z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext k
      exact congrArg z.1.2 (H.map_zero_left k)
  map_one_left z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · ext k
      exact congrArg z.1.2 (H.map_one_left k)

/-- For a contractible source, constant fiberwise maps and evaluation are
homotopy inverses. -/
theorem fiberwiseConst_homotopy_inverse (K : Type) [TopologicalSpace K]
    [LocallyCompactSpace K] [ContractibleSpace K] :
    ∃ k : K, ((fiberwiseConst π K).comp (fiberwiseEval π k)).Homotopic
      (ContinuousMap.id (FiberwiseMap π K)) := by
  obtain ⟨k, ⟨H⟩⟩ := id_nullhomotopic K
  refine ⟨k, ⟨?_⟩⟩
  simpa only [fiberwisePrecomp_id, fiberwisePrecomp_const] using
    (fiberwisePrecompHomotopy π H).symm

/-- Straight-line contraction of a topological standard simplex to its first vertex. -/
def simplexContraction (n : SimplexCategory) :
    (ContinuousMap.id (SimplexCategory.toTop.{0}.obj n)).Homotopy
      (ContinuousMap.const _ (ULift.up (StdSimplex.single (0 : Fin (n.len + 1))))) where
  toFun z := ULift.up (convexCombPair (R := ℝ) (X := StdSimplex ℝ (Fin (n.len + 1))) (unitInterval.symm z.1) z.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    z.2.down (StdSimplex.single 0))
  continuous_toFun := by
    apply continuous_uliftUp.comp
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).continuous_iff]
    apply continuous_pi
    intro i
    simp only [Function.comp_def, StdSimplex.weights_convexCombPair,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      unitInterval.coe_symm_eq]
    fun_prop
  map_zero_left z := by
    simp
    rfl
  map_one_left z := by
    simp
    rfl

/-- Constant fiberwise maps induce isomorphisms on singular homology. -/
def fiberwiseConstHomologyIso (K : Type) [TopologicalSpace K]
    [LocallyCompactSpace K] [ContractibleSpace K] (q : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E)) ≅
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (FiberwiseMap π K))) := by
  let k := Classical.choose (fiberwiseConst_homotopy_inverse π K)
  have hk := Classical.choose_spec (fiberwiseConst_homotopy_inverse π K)
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
  refine { hom := F.map (TopCat.ofHom (fiberwiseConst π K))
           inv := F.map (TopCat.ofHom (fiberwiseEval π k))
           hom_inv_id := ?_
           inv_hom_id := ?_ }
  · rw [← F.map_comp]
    exact F.map_id _
  · rw [← F.map_comp]
    calc
      _ = F.map (𝟙 (TopCat.of (FiberwiseMap π K))) := by
        obtain ⟨H⟩ := hk
        exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
          (C := ModuleCat.{0} ℤ)
          (f := TopCat.ofHom (fiberwiseEval π k) ≫ TopCat.ofHom (fiberwiseConst π K))
          (g := 𝟙 (TopCat.of (FiberwiseMap π K))) H (ModuleCat.of ℤ ℤ) q
      _ = _ := F.map_id _

/-- The homology isomorphism above is induced by the constant-map inclusion. -/
@[simp] theorem fiberwiseConstHomologyIso_hom (K : Type) [TopologicalSpace K]
    [LocallyCompactSpace K] [ContractibleSpace K] (q : ℕ) :
    (fiberwiseConstHomologyIso π K q).hom =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (fiberwiseConst π K)) := rfl

local instance simplexLocallyCompact (n : SimplexCategory) :
    LocallyCompactSpace (SimplexCategory.toTop.{0}.obj n) := by
  change LocallyCompactSpace (ULift (StdSimplex ℝ (Fin (n.len + 1))))
  have : LocallyCompactSpace (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).locallyCompactSpace
  exact Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance simplexContractible (n : SimplexCategory) :
    ContractibleSpace (SimplexCategory.toTop.{0}.obj n) :=
  (contractible_iff_id_nullhomotopic _).2
    ⟨ULift.up (StdSimplex.single 0), ⟨simplexContraction n⟩⟩

/-- Inner homology of the row construction is naturally constant in the
fiberwise-simplex direction. -/
def fiberwiseHomologyConstIso (q : ℕ) :
    fiberwiseSimplicial π ⋙
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)) ≅
    (Functor.const SimplexCategoryᵒᵖ).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E)) := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
  haveI (n : SimplexCategoryᵒᵖ) :
      IsIso ((CategoryTheory.Functor.whiskerRight (fiberwiseConstNat π) F).app n) := by
    change IsIso (fiberwiseConstHomologyIso π
      (SimplexCategory.toTop.{0}.obj n.unop) q).hom
    infer_instance
  haveI : IsIso (CategoryTheory.Functor.whiskerRight (fiberwiseConstNat π) F) :=
    NatIso.isIso_of_isIso_app _
  exact (asIso (CategoryTheory.Functor.whiskerRight (fiberwiseConstNat π) F)).symm ≪≫
    Functor.constComp _ (TopCat.of E) F

/-- The chain complex obtained by first taking singular homology of each
fiberwise mapping space is the alternating constant complex. -/
def dressRowsHomologyIso (q : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (dressRows π) ≅
    ChainComplex.alternatingConst.obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E)) :=
  homologyAlternatingIso (fiberwiseSimplicial π ⋙ integralChains) q _
    (fiberwiseHomologyConstIso π q)

/-- The row comparison is unchanged by a naturally homeomorphic model
of the fiberwise simplicial space. -/
def dressRowsHomologyIsoOfModel (V : SimplicialObject TopCat.{0})
    (e : ∀ n : SimplexCategoryᵒᵖ,
      V.obj n ≃ₜ FiberwiseMap π (SimplexCategory.toTop.{0}.obj n.unop))
    (he : ∀ (n m : SimplexCategoryᵒᵖ) (g : n ⟶ m) (v : V.obj n),
      (e m ((V.map g) v)).val.1 = (e n v).val.1 ∧
      (e m ((V.map g) v)).val.2 =
        ((e n v).val.2).comp (SimplexCategory.toTop.{0}.map g.unop).hom)
    (q : ℕ) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj
        (V ⋙ integralChains)) ≅
    ChainComplex.alternatingConst.obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E)) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).mapIso
      ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).mapIso
        (CategoryTheory.Functor.isoWhiskerRight (fiberwiseModelIso π V e he) integralChains)) ≪≫
    dressRowsHomologyIso π q

end Submission.Obl.hs304_dress_row_homology_chains
