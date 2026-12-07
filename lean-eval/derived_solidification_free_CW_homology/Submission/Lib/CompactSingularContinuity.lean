-- Adapted from: here:o011
import Mathlib
import ChallengeDeps
import Submission.Lib.ExactColimitHomology

noncomputable section

namespace Submission.Lib.CompactSingularContinuity

open CategoryTheory Limits Submission.Lib.ExactColimitHomology LightCondensed.Solid

variable {I : Type} [SmallCategory I] {K : I ⥤ TopCat} (c : Cocone K)
    (hcompact : ∀ (T : TopCat) [CompactSpace T],
      Nonempty (IsColimit ((coyoneda.obj (Opposite.op T)).mapCocone c)))

/-- Compact Hom tests imply continuity of the singular simplicial set. -/
def singularSetCoconeIsColimit_of_compact :
    IsColimit (TopCat.toSSet.mapCocone c) := by
  apply evaluationJointlyReflectsColimits
  intro n
  letI : CompactSpace (SimplexCategory.toTop.{0}.obj n.unop) := by
    change CompactSpace (ULift.{0} (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))))
    infer_instance
  change IsColimit (((coyoneda.obj (Opposite.op (SimplexCategory.toTop.{0}.obj n.unop))) ⋙
    uliftFunctor.{0}).mapCocone c)
  exact isColimitOfPreserves uliftFunctor (hcompact (SimplexCategory.toTop.obj n.unop)).some

/-- Compact Hom tests imply continuity of the singular-chain complex. -/
def singularComplexCoconeIsColimit_of_compact :
    IsColimit (singularChainsLightCondAbComplexFunctor.mapCocone c) := by
  letI : PreservesColimitsOfSize.{0,0} (LightCondensed.discrete (ModuleCat ℤ)) :=
    (LightCondensed.discreteUnderlyingAdj (ModuleCat ℤ)).leftAdjoint_preservesColimits
  change IsColimit ((ComplexShape.embeddingDownNat.extendFunctor LightCondAb).mapCocone
    (((LightCondensed.discrete (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)).mapCocone
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ))).mapCocone c)))
  apply isColimitExtendMapCocone ComplexShape.embeddingDownNat
  apply isColimitOfPreserves
    ((LightCondensed.discrete (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ))
  exact isColimitSimplicialChainsMapCocone (singularSetCoconeIsColimit_of_compact c hcompact)
    (ModuleCat.of ℤ ℤ)

/-- For filtered compactly tested diagrams, singular derived homology has the canonical
colimit cocone in the category of light condensed abelian groups. -/
def singularHomologyCoconeIsColimit_of_compact [IsFiltered I] (n : ℤ) :
    IsColimit ((singularChainsLightCondAbDerivedFunctor ⋙
      DerivedCategory.homologyFunctor LightCondAb n).mapCocone c) := by
  let h := isColimitHomologyMapCocone (singularComplexCoconeIsColimit_of_compact c hcompact) n
  exact IsColimit.mapCoconeEquiv
    (Functor.isoWhiskerLeft singularChainsLightCondAbComplexFunctor
      (DerivedCategory.homologyFunctorFactors LightCondAb n).symm) h

end Submission.Lib.CompactSingularContinuity
