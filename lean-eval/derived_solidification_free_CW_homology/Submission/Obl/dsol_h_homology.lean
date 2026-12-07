import Mathlib
import ChallengeDeps
open CategoryTheory Limits
noncomputable section
namespace Submission.Obl.dsol_h_homology

local instance discrete_preservesFiniteLimits :
    PreservesFiniteLimits (LightCondensed.discrete (ModuleCat ℤ)) := by
  dsimp [LightCondensed.discrete, constantSheaf]
  infer_instance

local instance discrete_preservesColimits :
    PreservesColimits (LightCondensed.discrete (ModuleCat ℤ)) :=
  (LightCondensed.discreteUnderlyingAdj _).leftAdjoint_preservesColimits

universe w w' v v' u u'

def exactFunctorHomologyIso {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D]
    [HasDerivedCategory.{w'} D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : DerivedCategory C) (n : ℤ) :
    F.obj ((DerivedCategory.homologyFunctor C n).obj E) ≅
      (DerivedCategory.homologyFunctor D n).obj (F.mapDerivedCategory.obj E) := by
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  exact F.mapIso ((DerivedCategory.homologyFunctor C n).mapIso e.symm) ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C n).app K) ≪≫
    ((K.sc n).mapHomologyIso F).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors D n).app
      ((F.mapHomologicalComplex _).obj K)).symm ≪≫
    (DerivedCategory.homologyFunctor D n).mapIso
      ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e)

def singularChainsHomologyIso (X : TopCat) (n : ℕ) :
    (DerivedCategory.homologyFunctor LightCondAb (-(n : ℤ))).obj
      (LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.obj X) ≅
        LightCondensed.Solid.singularHomologyLightCondAb X n := by
  let K := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj X
  let F := LightCondensed.discrete (ModuleCat ℤ)
  exact (DerivedCategory.homologyFunctorFactors LightCondAb (-(n : ℤ))).app _ ≪≫
    (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingDownNat (j := n) rfl) ≪≫
    (K.sc n).mapHomologyIso F

def homologyComparison (X : TopCat) (E : LightCondensed.Solid.DSolid) (n : ℕ)
    (e : LightCondensed.Solid.derivedInclusion.obj E ≅
      LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.obj X) :
    LightCondensed.isSolid.ι.obj
      ((DerivedCategory.homologyFunctor LightCondensed.Solid (-(n : ℤ))).obj E) ≅
        LightCondensed.Solid.singularHomologyLightCondAb X n :=
  exactFunctorHomologyIso LightCondensed.isSolid.ι E _ ≪≫
    (DerivedCategory.homologyFunctor LightCondAb (-(n : ℤ))).mapIso e ≪≫
      singularChainsHomologyIso X n

end Submission.Obl.dsol_h_homology


theorem Submission.dsol_h_homology :
    ∀ (X : TopCat) (E : LightCondensed.Solid.DSolid) (n : ℕ),
      (LightCondensed.Solid.derivedInclusion.obj E ≅
          LightCondensed.Solid.singularChainsLightCondAbDerivedFunctor.obj X) →
        Nonempty (LightCondensed.isSolid.ι.obj
            ((DerivedCategory.homologyFunctor LightCondensed.Solid (-(n : ℤ))).obj E) ≅
          LightCondensed.Solid.singularHomologyLightCondAb X n) :=
  fun X E n e => ⟨Submission.Obl.dsol_h_homology.homologyComparison X E n e⟩
