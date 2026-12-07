import Submission.MorseFiniteModel
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

open LeanEval.Geometry.MorseInequalities
open scoped Manifold ContDiff ContinuousMap Topology

namespace Submission

noncomputable section

namespace RelativeSingular

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicTopology
open MorseFiltration MorseFlow MorseFiniteModel
open Simplicial

abbrev RealSingularChainFunctor :
    TopCat ⥤ ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
    (ModuleCat.of ℝ ℝ)

abbrev RealSingularChainComplex (X : TopCat) :
    ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  RealSingularChainFunctor.obj X

abbrev RealSingularChain (X : TopCat) (n : ℕ) : ModuleCat.{0} ℝ :=
  (RealSingularChainComplex X).X n

abbrev realSingularDifferential (X : TopCat) (i j : ℕ) :
    RealSingularChain X i ⟶ RealSingularChain X j :=
  (RealSingularChainComplex X).d i j

abbrev realSingularChainMap {X Y : TopCat} (f : X ⟶ Y) :
    RealSingularChainComplex X ⟶ RealSingularChainComplex Y :=
  RealSingularChainFunctor.map f

instance topPairMap_mono (P : TopPair) : Mono P.map :=
  (TopCat.mono_iff_injective P.map).mpr (TopPair.isEmbedding_map P).injective

set_option backward.isDefEq.respectTransparency false in
noncomputable def adjacentSublevelPair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} (data : CriticalValueFiltration I f) (edge : data.AdjacentIndex) :
    TopPair :=
  TopPair.of (TopCat.ofHom (sublevelInclusion f (data.filtrationLevelAt_lt_right edge).le))
    (by
      change Topology.IsEmbedding (Set.inclusion (data.filtrationStageAt_subset_right edge))
      exact Topology.IsEmbedding.inclusion _)

set_option backward.isDefEq.respectTransparency false in
noncomputable def modelStepComparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {hf : IsMorseFunction I f}
    {data : CriticalValueFiltration I f} {edge : data.AdjacentIndex}
    (step : MorseModelStep I f hf data edge) :
    step.pair ⟶ adjacentSublevelPair data edge :=
  TopPair.ofHom (TopCat.ofHom step.target.equivalence.toFun)
    (TopCat.ofHom step.source.equivalence.toFun) (by
      ext x
      exact (step.comparison x).symm)

abbrev pairChainMap (P : TopPair) :
    RealSingularChainComplex P.snd ⟶ RealSingularChainComplex P.fst :=
  realSingularChainMap P.map

noncomputable instance pairChainMap_mono (P : TopPair) : Mono (pairChainMap P) := by
  change Mono (RealSingularChainFunctor.map P.map)
  infer_instance

noncomputable abbrev relativeSingularChainComplex (P : TopPair) :
    ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  cokernel (pairChainMap P)

noncomputable abbrev relativeProjection (P : TopPair) :
    RealSingularChainComplex P.fst ⟶ relativeSingularChainComplex P :=
  cokernel.π (pairChainMap P)

noncomputable instance relativeProjection_f_epi (P : TopPair) (n : ℕ) :
    Epi ((relativeProjection P).f n) := by
  change Epi ((cokernel.π (pairChainMap P)).f n)
  infer_instance

noncomputable def relativeChainObjectIsoCokernel (P : TopPair) (n : ℕ) :
    (relativeSingularChainComplex P).X n ≅ cokernel ((pairChainMap P).f n) :=
  PreservesCokernel.iso (HomologicalComplex.eval _ _ n) (pairChainMap P) ≪≫
    cokernelIsoOfEq (HomologicalComplex.eval_map _ _ n (pairChainMap P))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeProjection_f_comp_relativeChainObjectIsoCokernel_hom
    (P : TopPair) (n : ℕ) :
    (relativeProjection P).f n ≫ (relativeChainObjectIsoCokernel P n).hom =
      cokernel.π ((pairChainMap P).f n) := by
  change (HomologicalComplex.eval (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) n).map
      (cokernel.π (pairChainMap P)) ≫
        ((PreservesCokernel.iso
          (HomologicalComplex.eval (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) n)
          (pairChainMap P)) ≪≫
            cokernelIsoOfEq
              (HomologicalComplex.eval_map
                (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) n (pairChainMap P))).hom = _
  rw [Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
    π_comp_cokernelIsoOfEq_hom]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cokernel_π_comp_relativeChainObjectIsoCokernel_inv
    (P : TopPair) (n : ℕ) :
    cokernel.π ((pairChainMap P).f n) ≫
        (relativeChainObjectIsoCokernel P n).inv =
      (relativeProjection P).f n := by
  rw [← cancel_mono (relativeChainObjectIsoCokernel P n).hom]
  simp [relativeProjection_f_comp_relativeChainObjectIsoCokernel_hom]

noncomputable def relativeChainObjectIsoQuotient (P : TopPair) (n : ℕ) :
    (relativeSingularChainComplex P).X n ≅
      ModuleCat.of ℝ (RealSingularChain P.fst n ⧸ LinearMap.range ((pairChainMap P).f n).hom) :=
  relativeChainObjectIsoCokernel P n ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((pairChainMap P).f n)

noncomputable def relativeShortComplex (P : TopPair) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℝ) ℕ) :=
  ShortComplex.mk (pairChainMap P) (relativeProjection P)
    (cokernel.condition (pairChainMap P))

theorem relativeShortExact (P : TopPair) :
    (relativeShortComplex P).ShortExact := by
  change (ShortComplex.mk (pairChainMap P) (cokernel.π (pairChainMap P))
    (cokernel.condition (pairChainMap P))).ShortExact
  apply ShortComplex.ShortExact.mk'
  · exact ShortComplex.exact_cokernel (pairChainMap P)
  · infer_instance
  · infer_instance

abbrev pairSubspaceChainMap {X Y : TopPair} (φ : X ⟶ Y) :
    RealSingularChainComplex X.snd ⟶ RealSingularChainComplex Y.snd :=
  realSingularChainMap (TopPair.Hom.snd φ)

abbrev pairTotalChainMap {X Y : TopPair} (φ : X ⟶ Y) :
    RealSingularChainComplex X.fst ⟶ RealSingularChainComplex Y.fst :=
  realSingularChainMap (TopPair.Hom.fst φ)

theorem pairChainMap_naturality {X Y : TopPair} (φ : X ⟶ Y) :
    pairChainMap X ≫ pairTotalChainMap φ =
      pairSubspaceChainMap φ ≫ pairChainMap Y := by
  change RealSingularChainFunctor.map X.map ≫
      RealSingularChainFunctor.map (TopPair.Hom.fst φ) =
    RealSingularChainFunctor.map (TopPair.Hom.snd φ) ≫ RealSingularChainFunctor.map Y.map
  rw [← RealSingularChainFunctor.map_comp, ← RealSingularChainFunctor.map_comp,
    TopPair.Hom.w φ]

noncomputable def relativeChainMap {X Y : TopPair} (φ : X ⟶ Y) :
    relativeSingularChainComplex X ⟶ relativeSingularChainComplex Y :=
  cokernel.map (pairChainMap X) (pairChainMap Y)
    (pairSubspaceChainMap φ) (pairTotalChainMap φ) (pairChainMap_naturality φ)

@[reassoc (attr := simp)]
theorem relativeProjection_naturality {X Y : TopPair} (φ : X ⟶ Y) :
    relativeProjection X ≫ relativeChainMap φ =
      pairTotalChainMap φ ≫ relativeProjection Y := by
  change cokernel.π (pairChainMap X) ≫
      cokernel.desc (pairChainMap X)
        (pairTotalChainMap φ ≫ cokernel.π (pairChainMap Y)) _ = _
  rw [cokernel.π_desc]

@[simps!]
noncomputable def relativeShortComplexMap {X Y : TopPair} (φ : X ⟶ Y) :
    relativeShortComplex X ⟶ relativeShortComplex Y :=
  ShortComplex.homMk (pairSubspaceChainMap φ) (pairTotalChainMap φ)
    (relativeChainMap φ) (pairChainMap_naturality φ).symm
    (relativeProjection_naturality φ).symm

@[simp]
theorem relativeChainMap_id (X : TopPair) :
    relativeChainMap (𝟙 X) = 𝟙 (relativeSingularChainComplex X) := by
  apply (cancel_epi (cokernel.π (pairChainMap X))).1
  change relativeProjection X ≫ relativeChainMap (𝟙 X) =
    relativeProjection X ≫ 𝟙 (relativeSingularChainComplex X)
  rw [relativeProjection_naturality]
  change RealSingularChainFunctor.map (𝟙 X.fst) ≫ relativeProjection X =
    relativeProjection X
  rw [RealSingularChainFunctor.map_id, Category.id_comp]

@[reassoc]
theorem relativeChainMap_comp {X Y Z : TopPair} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    relativeChainMap (φ ≫ ψ) = relativeChainMap φ ≫ relativeChainMap ψ := by
  apply (cancel_epi (cokernel.π (pairChainMap X))).1
  change relativeProjection X ≫ relativeChainMap (φ ≫ ψ) =
    relativeProjection X ≫ (relativeChainMap φ ≫ relativeChainMap ψ)
  have htotal : pairTotalChainMap (φ ≫ ψ) =
      pairTotalChainMap φ ≫ pairTotalChainMap ψ := by
    exact RealSingularChainFunctor.map_comp _ _
  calc
    relativeProjection X ≫ relativeChainMap (φ ≫ ψ) =
        pairTotalChainMap (φ ≫ ψ) ≫ relativeProjection Z :=
      relativeProjection_naturality (φ ≫ ψ)
    _ = (pairTotalChainMap φ ≫ pairTotalChainMap ψ) ≫ relativeProjection Z := by
      rw [htotal]
    _ = pairTotalChainMap φ ≫ (pairTotalChainMap ψ ≫ relativeProjection Z) := by
      rw [Category.assoc]
    _ = pairTotalChainMap φ ≫ (relativeProjection Y ≫ relativeChainMap ψ) := by
      rw [relativeProjection_naturality]
    _ = (pairTotalChainMap φ ≫ relativeProjection Y) ≫ relativeChainMap ψ := by
      rw [Category.assoc]
    _ = (relativeProjection X ≫ relativeChainMap φ) ≫ relativeChainMap ψ := by
      rw [relativeProjection_naturality]
    _ = relativeProjection X ≫ (relativeChainMap φ ≫ relativeChainMap ψ) := by
      rw [Category.assoc]

@[simp]
theorem relativeShortComplexMap_id (X : TopPair) :
    relativeShortComplexMap (𝟙 X) = 𝟙 (relativeShortComplex X) := by
  apply ShortComplex.hom_ext
  · exact RealSingularChainFunctor.map_id X.snd
  · exact RealSingularChainFunctor.map_id X.fst
  · exact relativeChainMap_id X

@[reassoc]
theorem relativeShortComplexMap_comp {X Y Z : TopPair} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    relativeShortComplexMap (φ ≫ ψ) =
      relativeShortComplexMap φ ≫ relativeShortComplexMap ψ := by
  apply ShortComplex.hom_ext
  · exact RealSingularChainFunctor.map_comp _ _
  · exact RealSingularChainFunctor.map_comp _ _
  · exact relativeChainMap_comp φ ψ

noncomputable def relativeShortComplexFunctor :
    TopPair ⥤ ShortComplex (ChainComplex (ModuleCat.{0} ℝ) ℕ) where
  obj := relativeShortComplex
  map := relativeShortComplexMap
  map_id := relativeShortComplexMap_id
  map_comp := relativeShortComplexMap_comp

noncomputable def relativeSingularChainFunctor :
    TopPair ⥤ ChainComplex (ModuleCat.{0} ℝ) ℕ where
  obj := relativeSingularChainComplex
  map := relativeChainMap
  map_id := relativeChainMap_id
  map_comp := relativeChainMap_comp

abbrev RelativeSingularHomology (P : TopPair) (n : ℕ) : ModuleCat.{0} ℝ :=
  (relativeSingularChainComplex P).homology n

noncomputable def relativeHomologyMap {X Y : TopPair} (φ : X ⟶ Y) (n : ℕ) :
    RelativeSingularHomology X n ⟶ RelativeSingularHomology Y n :=
  HomologicalComplex.homologyMap (relativeChainMap φ) n

abbrev AbsoluteSingularHomology (X : TopCat) (n : ℕ) : ModuleCat.{0} ℝ :=
  (RealSingularChainComplex X).homology n

noncomputable def absoluteHomologyMap {X Y : TopCat} (f : X ⟶ Y) (n : ℕ) :
    AbsoluteSingularHomology X n ⟶ AbsoluteSingularHomology Y n :=
  HomologicalComplex.homologyMap (realSingularChainMap f) n

@[reassoc]
theorem absoluteHomologyMap_pairChainMap_naturality
    {X Y : TopPair} (φ : X ⟶ Y) (n : ℕ) :
    absoluteHomologyMap (TopPair.Hom.snd φ) n ≫
        HomologicalComplex.homologyMap (pairChainMap Y) n =
      HomologicalComplex.homologyMap (pairChainMap X) n ≫
        absoluteHomologyMap (TopPair.Hom.fst φ) n := by
  change HomologicalComplex.homologyMap (pairSubspaceChainMap φ) n ≫
      HomologicalComplex.homologyMap (pairChainMap Y) n =
    HomologicalComplex.homologyMap (pairChainMap X) n ≫
      HomologicalComplex.homologyMap (pairTotalChainMap φ) n
  rw [← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, pairChainMap_naturality]

@[reassoc]
theorem absoluteRelativeHomologyMap_naturality
    {X Y : TopPair} (φ : X ⟶ Y) (n : ℕ) :
    absoluteHomologyMap (TopPair.Hom.fst φ) n ≫
        HomologicalComplex.homologyMap (relativeProjection Y) n =
      HomologicalComplex.homologyMap (relativeProjection X) n ≫
        relativeHomologyMap φ n := by
  change HomologicalComplex.homologyMap (pairTotalChainMap φ) n ≫
      HomologicalComplex.homologyMap (relativeProjection Y) n =
    HomologicalComplex.homologyMap (relativeProjection X) n ≫
      HomologicalComplex.homologyMap (relativeChainMap φ) n
  rw [← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, relativeProjection_naturality]

noncomputable def relativeConnecting (P : TopPair) (n : ℕ) :
    RelativeSingularHomology P (n + 1) ⟶ AbsoluteSingularHomology P.snd n :=
  (relativeShortExact P).δ (n + 1) n (by simp)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeConnecting_naturality
    {X Y : TopPair} (φ : X ⟶ Y) (n : ℕ) :
    relativeConnecting X n ≫ absoluteHomologyMap (TopPair.Hom.snd φ) n =
      relativeHomologyMap φ (n + 1) ≫ relativeConnecting Y n := by
  exact HomologicalComplex.HomologySequence.δ_naturality
    (relativeShortComplexMap φ) (relativeShortExact X) (relativeShortExact Y)
    (n + 1) n (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem relativeHomology_exact_subspace_total (P : TopPair) (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (pairChainMap P) n)
      (HomologicalComplex.homologyMap (relativeProjection P) n)
      (by
        rw [← HomologicalComplex.homologyMap_comp]
        have hzero : pairChainMap P ≫ relativeProjection P = 0 := by
          exact cokernel.condition (pairChainMap P)
        rw [hzero, HomologicalComplex.homologyMap_zero])).Exact := by
  exact (relativeShortExact P).homology_exact₂ n

set_option backward.isDefEq.respectTransparency false in
theorem relativeHomology_exact_total_relative (P : TopPair) (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (relativeProjection P) (n + 1))
      (relativeConnecting P n)
      (by apply (relativeShortExact P).comp_δ)).Exact := by
  exact (relativeShortExact P).homology_exact₃ (n + 1) n (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem relativeHomology_exact_relative_subspace (P : TopPair) (n : ℕ) :
    (ShortComplex.mk
      (relativeConnecting P n)
      (HomologicalComplex.homologyMap (pairChainMap P) n)
      (by apply (relativeShortExact P).δ_comp)).Exact := by
  exact (relativeShortExact P).homology_exact₁ (n + 1) n (by simp)

structure PairChainHomotopy {X Y : TopPair} (φ ψ : X ⟶ Y) where
  total : _root_.Homotopy (pairTotalChainMap φ) (pairTotalChainMap ψ)
  subspace : _root_.Homotopy (pairSubspaceChainMap φ) (pairSubspaceChainMap ψ)
  naturality : ∀ i j,
    (pairChainMap X).f i ≫ total.hom i j =
      subspace.hom i j ≫ (pairChainMap Y).f j

universe u v

private theorem simplicialChainHomotopy_precomp
    {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y X' : SimplicialObject C} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) (p : X' ⟶ X) (i j : ℕ) :
    ((alternatingFaceMapComplex C).map p).f i ≫ H.toChainHomotopy.hom i j =
      (H.precomp p).toChainHomotopy.hom i j := by
  by_cases hij : i + 1 = j
  · subst j
    simp only [SimplicialObject.Homotopy.toChainHomotopy,
      SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
      SimplicialObject.Homotopy.precomp_h]
    change p.app _ ≫ (-∑ k : Fin (i + 1), (-1 : ℤ) ^ (k : ℕ) • H.h k) = _
    simp only [Preadditive.comp_neg, Preadditive.comp_sum, Preadditive.comp_zsmul]
  · rw [H.toChainHomotopy.zero i j hij,
      (H.precomp p).toChainHomotopy.zero i j hij]
    exact Limits.comp_zero

private theorem simplicialChainHomotopy_postcomp
    {C : Type u} [Category.{v} C] [Preadditive C]
    {X Y Y' : SimplicialObject C} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) (p : Y ⟶ Y') (i j : ℕ) :
    H.toChainHomotopy.hom i j ≫ ((alternatingFaceMapComplex C).map p).f j =
      (H.postcomp p).toChainHomotopy.hom i j := by
  by_cases hij : i + 1 = j
  · subst j
    simp only [SimplicialObject.Homotopy.toChainHomotopy,
      SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
      SimplicialObject.Homotopy.postcomp_h]
    change (-∑ k : Fin (i + 1), (-1 : ℤ) ^ (k : ℕ) • H.h k) ≫ p.app _ = _
    simp only [Preadditive.neg_comp, Preadditive.sum_comp, Preadditive.zsmul_comp]
  · rw [H.toChainHomotopy.zero i j hij,
      (H.postcomp p).toChainHomotopy.zero i j hij]
    exact Limits.zero_comp

noncomputable def pairChainHomotopyOfTopPairHomotopy
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : TopPair.Homotopy φ ψ) :
    PairChainHomotopy φ ψ where
  total := H.fst.singularChainComplexFunctorObjMap (ModuleCat.of ℝ ℝ)
  subspace := H.snd.singularChainComplexFunctorObjMap (ModuleCat.of ℝ ℝ)
  naturality i j := by
    let R := ModuleCat.of ℝ ℝ
    let F := sigmaConst.obj R
    let HT := H.fst.toSSet.toSimplicialObjectHomotopy.whiskerRight F
    let HS := H.snd.toSSet.toSimplicialObjectHomotopy.whiskerRight F
    let pX := ((SimplicialObject.whiskering (Type _) (ModuleCat.{0} ℝ)).obj F).map
      (TopCat.toSSet.map X.map)
    let pY := ((SimplicialObject.whiskering (Type _) (ModuleCat.{0} ℝ)).obj F).map
      (TopCat.toSSet.map Y.map)
    change ((alternatingFaceMapComplex (ModuleCat.{0} ℝ)).map pX).f i ≫
        HT.toChainHomotopy.hom i j =
      HS.toChainHomotopy.hom i j ≫
        ((alternatingFaceMapComplex (ModuleCat.{0} ℝ)).map pY).f j
    rw [simplicialChainHomotopy_precomp, simplicialChainHomotopy_postcomp]
    have hSSet :
        (TopCat.toSSet.map X.map ▷ Δ[1]) ≫ H.fst.toSSet.h =
          H.snd.toSSet.h ≫ TopCat.toSSet.map Y.map := by
      dsimp [TopCat.Homotopy.toSSet]
      rw [← MonoidalCategory.whisker_exchange_assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc]
      simp only [Category.assoc, ← TopCat.toSSet.map_comp, H.w]
    by_cases hij : i + 1 = j
    · subst j
      simp only [SimplicialObject.Homotopy.toChainHomotopy,
        SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
        SimplicialObject.Homotopy.precomp_h,
        SimplicialObject.Homotopy.postcomp_h]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro k _
      apply congrArg ((-1 : ℤ) ^ (k : ℕ) • ·)
      dsimp [HT, HS, pX, pY]
      simp only [Functor.whiskeringRight_obj_obj,
        SimplicialObject.Homotopy.whiskerRight_h]
      have hbase :
          (TopCat.toSSet.map X.map).app _ ≫
              H.fst.toSSet.toSimplicialObjectHomotopy.h k =
            H.snd.toSSet.toSimplicialObjectHomotopy.h k ≫
              (TopCat.toSSet.map Y.map).app _ := by
        ext simplex
        have hs :
            (SSet.yonedaEquiv.symm
                ((TopCat.toSSet.map X.map).app _ simplex) ▷ Δ[1]) ≫ H.fst.toSSet.h =
              (SSet.yonedaEquiv.symm simplex ▷ Δ[1]) ≫
                H.snd.toSSet.h ≫ TopCat.toSSet.map Y.map := by
          calc
            _ = ((SSet.yonedaEquiv.symm simplex ≫ TopCat.toSSet.map X.map) ▷ Δ[1]) ≫
                  H.fst.toSSet.h := by rw [SSet.yonedaEquiv_symm_comp]
            _ = (SSet.yonedaEquiv.symm simplex ▷ Δ[1]) ≫
                  (TopCat.toSSet.map X.map ▷ Δ[1]) ≫ H.fst.toSSet.h := by
              rw [MonoidalCategory.comp_whiskerRight]
              exact Category.assoc _ _ _
            _ = _ := by rw [hSSet]
        have hsApp := congrArg (fun q => q.app (Opposite.op ⦋i + 1⦌)) hs
        have hsElem := ConcreteCategory.congr_hom hsApp
          (SSet.prodStdSimplex₁.nonDegenerateEquiv k).1
        simpa only [SSet.Homotopy.toSimplicialObjectHomotopy,
          TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.hom_ofHom,
          TypeCat.Fun.coe_mk, ← Category.assoc,
          NatTrans.comp_app_apply] using hsElem
      exact (F.map_comp _ _).symm.trans ((congrArg F.map hbase).trans (F.map_comp _ _))
    · rw [(HT.precomp pX).toChainHomotopy.zero i j hij,
        (HS.postcomp pY).toChainHomotopy.zero i j hij]

noncomputable def relativeHomotopyComponent
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : PairChainHomotopy φ ψ) (i j : ℕ) :
    (relativeSingularChainComplex X).X i ⟶ (relativeSingularChainComplex Y).X j :=
  (relativeChainObjectIsoCokernel X i).hom ≫
    cokernel.desc ((pairChainMap X).f i)
      (H.total.hom i j ≫ cokernel.π ((pairChainMap Y).f j)) (by
        rw [← Category.assoc, H.naturality i j, Category.assoc,
          cokernel.condition, comp_zero]) ≫
    (relativeChainObjectIsoCokernel Y j).inv

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem relativeProjection_f_comp_relativeHomotopyComponent
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : PairChainHomotopy φ ψ) (i j : ℕ) :
    (relativeProjection X).f i ≫ relativeHomotopyComponent H i j =
      H.total.hom i j ≫ (relativeProjection Y).f j := by
  calc
    (relativeProjection X).f i ≫ relativeHomotopyComponent H i j =
        cokernel.π ((pairChainMap X).f i) ≫
          cokernel.desc ((pairChainMap X).f i)
            (H.total.hom i j ≫ cokernel.π ((pairChainMap Y).f j)) (by
              rw [← Category.assoc, H.naturality i j, Category.assoc,
                cokernel.condition, comp_zero]) ≫
          (relativeChainObjectIsoCokernel Y j).inv := by
      rw [relativeHomotopyComponent, ← Category.assoc,
        relativeProjection_f_comp_relativeChainObjectIsoCokernel_hom]
    _ = H.total.hom i j ≫ cokernel.π ((pairChainMap Y).f j) ≫
          (relativeChainObjectIsoCokernel Y j).inv := by
      rw [cokernel.π_desc_assoc, Category.assoc]
    _ = H.total.hom i j ≫ (relativeProjection Y).f j := by
      rw [cokernel_π_comp_relativeChainObjectIsoCokernel_inv]

noncomputable def relativeChainHomotopy
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : PairChainHomotopy φ ψ) :
    _root_.Homotopy (relativeChainMap φ) (relativeChainMap ψ) where
  hom := relativeHomotopyComponent H
  zero i j hij := by
    apply (cancel_epi ((relativeProjection X).f i)).1
    rw [relativeProjection_f_comp_relativeHomotopyComponent]
    rw [H.total.zero i j hij, zero_comp]
    simp
  comm i := by
    apply (cancel_epi ((relativeProjection X).f i)).1
    have hφ : (relativeProjection X).f i ≫ (relativeChainMap φ).f i =
        (pairTotalChainMap φ).f i ≫ (relativeProjection Y).f i := by
      have h := congrArg (fun k => k.f i) (relativeProjection_naturality φ)
      change (relativeProjection X).f i ≫ (relativeChainMap φ).f i =
        (pairTotalChainMap φ).f i ≫ (relativeProjection Y).f i at h
      exact h
    have hψ : (relativeProjection X).f i ≫ (relativeChainMap ψ).f i =
        (pairTotalChainMap ψ).f i ≫ (relativeProjection Y).f i := by
      have h := congrArg (fun k => k.f i) (relativeProjection_naturality ψ)
      change (relativeProjection X).f i ≫ (relativeChainMap ψ).f i =
        (pairTotalChainMap ψ).f i ≫ (relativeProjection Y).f i at h
      exact h
    have hdNext : (relativeProjection X).f i ≫
        dNext i (relativeHomotopyComponent H) =
          dNext i H.total.hom ≫ (relativeProjection Y).f i := by
      rw [← dNext_comp_left]
      rw [show (fun a b => (relativeProjection X).f a ≫
          relativeHomotopyComponent H a b) =
          (fun a b => H.total.hom a b ≫ (relativeProjection Y).f b) by
        funext a b
        exact relativeProjection_f_comp_relativeHomotopyComponent H a b]
      exact dNext_comp_right _ _ _
    have hprevD : (relativeProjection X).f i ≫
        prevD i (relativeHomotopyComponent H) =
          prevD i H.total.hom ≫ (relativeProjection Y).f i := by
      rw [← prevD_comp_left]
      rw [show (fun a b => (relativeProjection X).f a ≫
          relativeHomotopyComponent H a b) =
          (fun a b => H.total.hom a b ≫ (relativeProjection Y).f b) by
        funext a b
        exact relativeProjection_f_comp_relativeHomotopyComponent H a b]
      exact prevD_comp_right _ _ _
    rw [Preadditive.comp_add, Preadditive.comp_add, hφ, hψ, hdNext, hprevD]
    rw [← Preadditive.add_comp, ← Preadditive.add_comp, ← H.total.comm]

theorem relativeHomologyMap_eq_of_pairChainHomotopy
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : PairChainHomotopy φ ψ) (n : ℕ) :
    relativeHomologyMap φ n = relativeHomologyMap ψ n :=
  (relativeChainHomotopy H).homologyMap_eq n

noncomputable def relativeChainHomotopyOfTopPairHomotopy
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : TopPair.Homotopy φ ψ) :
    _root_.Homotopy (relativeChainMap φ) (relativeChainMap ψ) :=
  relativeChainHomotopy (pairChainHomotopyOfTopPairHomotopy H)

theorem relativeHomologyMap_eq_of_homotopy
    {X Y : TopPair} {φ ψ : X ⟶ Y} (H : TopPair.Homotopy φ ψ) (n : ℕ) :
    relativeHomologyMap φ n = relativeHomologyMap ψ n :=
  (relativeChainHomotopyOfTopPairHomotopy H).homologyMap_eq n

end RelativeSingular

end

end Submission
