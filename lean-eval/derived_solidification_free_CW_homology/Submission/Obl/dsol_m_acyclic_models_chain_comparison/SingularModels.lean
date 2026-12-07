import Submission.Obl.dsol_m_acyclic_models_chain_comparison.Models
import Submission.Lib.DiscreteChainTransport
import Submission.Seed.dglib.Topology.Homology.SingularPair

/-! Natural singular-chain augmentations and the coefficient isomorphism at a point. -/

noncomputable section

open CategoryTheory Limits LightCondensed
open Submission.Lib.DiscreteChainTransport

namespace Submission.Obl.dsol_m_acyclic_models_chain_comparison

abbrev integerModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

abbrev integralSingularChains : TopCat ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj integerModule

/-- The singular chains of the point contract onto the coefficient in degree zero. -/
def singularPointHomotopyEquiv :
    HomotopyEquiv (integralSingularChains.obj point)
      ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj integerModule) :=
  (HomotopyEquiv.ofIso
    (AlgebraicTopology.singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) integerModule point)).trans
    ((ChainComplex.alternatingConstHomotopyEquiv _).trans
      (HomotopyEquiv.ofIso ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).mapIso
        (coproductUniqueIso (fun _ : point ↦ integerModule)))))

/-- Discretization followed by the degree change sends a single complex to a single complex. -/
def discreteChainSingleIso (M : ModuleCat.{0} ℤ) :
    discreteCochainFunctor.obj ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj M) ≅
      (CochainComplex.singleFunctor LightCondAb 0).obj
        ((LightCondensed.discrete (ModuleCat.{0} ℤ)).obj M) :=
  (ComplexShape.embeddingDownNat.extendFunctor LightCondAb).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (LightCondensed.discrete (ModuleCat.{0} ℤ)) (.down ℕ) 0).app M) ≪≫
    HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl

def singularPointIso :
    LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.obj point ≅
      (DerivedCategory.singleFunctor LightCondAb 0).obj
        ((LightCondensed.discrete (ModuleCat.{0} ℤ)).obj integerModule) := by
  have : IsIso (discreteChainDerivedFunctor.map singularPointHomotopyEquiv.hom) :=
    discreteChainDerived_map_isIso _
  exact asIso (discreteChainDerivedFunctor.map singularPointHomotopyEquiv.hom) ≪≫
    DerivedCategory.Q.mapIso (discreteChainSingleIso integerModule)

theorem singular_projection_isIso_of_contractible
    (X : TopCat) [ContractibleSpace X] :
    IsIso (LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.map (projection X)) := by
  let e : ContinuousMap.HomotopyEquiv X point := Classical.choice (ContractibleSpace.hequiv X point)
  have he : TopCat.ofHom e.toFun = projection X := by ext
  have h : QuasiIso
      (DifferentialGeometry.Topology.SingularPair.chainHomotopyEquiv integerModule e).hom :=
    inferInstance
  change QuasiIso (integralSingularChains.map (TopCat.ofHom e.toFun)) at h
  rw [he] at h
  exact discreteChainDerived_map_isIso (integralSingularChains.map (projection X))

/-- The singular augmentation is natural on all topological spaces. -/
def singularAugmentation :
    LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor ⟶
      (Functor.const TopCat).obj
        ((DerivedCategory.singleFunctor LightCondAb 0).obj
          ((LightCondensed.discrete (ModuleCat.{0} ℤ)).obj integerModule)) where
  app X := LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.map (projection X) ≫
    singularPointIso.hom
  naturality X Y f := by
    change LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.map f ≫
      (LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.map (projection Y) ≫ _) = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, comp_projection]

theorem singularAugmentation_isIso_of_contractible (X : TopCat) [ContractibleSpace X] :
    IsIso (singularAugmentation.app X) := by
  have := singular_projection_isIso_of_contractible X
  dsimp only [singularAugmentation]
  infer_instance

def singularChainAugmentation :
    integralSingularChains ⟶ (Functor.const TopCat).obj
      ((ChainComplex.single₀ (ModuleCat.{0} ℤ)).obj integerModule) where
  app X := integralSingularChains.map (projection X) ≫ singularPointHomotopyEquiv.hom
  naturality X Y f := by
    change integralSingularChains.map f ≫
      (integralSingularChains.map (projection Y) ≫ _) = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, comp_projection]

/-- A strict natural augmentation before localizing the chain complexes. -/
def singularComplexAugmentation :
    LightCondensed.Solid.singularChainsLightCondAbComplexFunctor ⟶
      (Functor.const TopCat).obj
        ((CochainComplex.singleFunctor LightCondAb 0).obj
          ((LightCondensed.discrete (ModuleCat.{0} ℤ)).obj integerModule)) where
  app X := discreteCochainFunctor.map (singularChainAugmentation.app X) ≫
    (discreteChainSingleIso integerModule).hom
  naturality X Y f := by
    change discreteCochainFunctor.map (integralSingularChains.map f) ≫
      (discreteCochainFunctor.map (singularChainAugmentation.app Y) ≫ _) = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp,
      singularChainAugmentation.naturality]
    simp

theorem Q_map_singularComplexAugmentation (X : TopCat) :
    DerivedCategory.Q.map (singularComplexAugmentation.app X) = singularAugmentation.app X := by
  change DerivedCategory.Q.map
    (discreteCochainFunctor.map
      (integralSingularChains.map (projection X) ≫ singularPointHomotopyEquiv.hom) ≫
        (discreteChainSingleIso integerModule).hom) = _
  simp only [Functor.map_comp, Category.assoc]
  rfl

theorem singularComplexAugmentation_quasiIso (X : TopCat) [ContractibleSpace X] :
    QuasiIso (singularComplexAugmentation.app X) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso LightCondAb _).mp
  rw [Q_map_singularComplexAugmentation]
  exact singularAugmentation_isIso_of_contractible X

end Submission.Obl.dsol_m_acyclic_models_chain_comparison
