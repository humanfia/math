import Submission.Obl.dsol_m_acyclic_models_chain_comparison.SingularModels
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex

/-! Discrete singular chains are singular chains with a discrete coefficient object. -/

noncomputable section
open CategoryTheory LightCondensed

namespace Submission.Obl.dsol_m_acyclic_models_chain_comparison

local instance : CategoryTheory.Limits.HasCoproducts.{0} LightCondAb := by
  intro I
  exact CategoryTheory.Sheaf.instHasColimitsOfShape
    (J := coherentTopology LightProfinite.{0}) (D := ModuleCat.{0} ℤ) (K := Discrete I)

local instance : (LightCondensed.discrete (ModuleCat.{0} ℤ)).Additive :=
  Submission.Lib.DiscreteChainTransport.discrete_additive

local instance : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0}
    (LightCondensed.discrete (ModuleCat.{0} ℤ)) :=
  (LightCondensed.discreteUnderlyingAdj (ModuleCat.{0} ℤ)).leftAdjoint_preservesColimits

local instance : ∀ I : Type, CategoryTheory.Limits.PreservesColimitsOfShape (Discrete I)
    (LightCondensed.discrete (ModuleCat.{0} ℤ)) := by
  intro I
  infer_instance

abbrev integerCondensed : LightCondAb :=
  (LightCondensed.discrete (ModuleCat.{0} ℤ)).obj integerModule

def singularDiscreteCoefficientChainIso :
    integralSingularChains ⋙ (LightCondensed.discrete (ModuleCat.{0} ℤ)).mapHomologicalComplex
      (.down ℕ) ≅
        (AlgebraicTopology.singularChainComplexFunctor.{0} LightCondAb).obj integerCondensed :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft TopCat.toSSet
      (SSet.chainComplexFunctorObjCompMapIso (LightCondensed.discrete (ModuleCat.{0} ℤ)) integerModule)

def singularDiscreteCoefficientIso :
    LightCondensed.Solid.singularChainsLightCondAbComplexFunctor ≅
      ((AlgebraicTopology.singularChainComplexFunctor.{0} LightCondAb).obj integerCondensed) ⋙
        ComplexShape.embeddingDownNat.extendFunctor LightCondAb :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight singularDiscreteCoefficientChainIso
      (ComplexShape.embeddingDownNat.extendFunctor LightCondAb)

end Submission.Obl.dsol_m_acyclic_models_chain_comparison
