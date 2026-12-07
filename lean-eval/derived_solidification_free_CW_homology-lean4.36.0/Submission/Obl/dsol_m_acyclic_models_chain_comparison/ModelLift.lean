import Submission.Obl.dsol_m_acyclic_models_chain_comparison.AcyclicModels

/-! Strict comparison lifts through morphisms which are quasi-isomorphisms on models. -/

noncomputable section

open CategoryTheory Limits CochainComplex Pretriangulated
open scoped Simplicial

namespace Submission.Obl.dsol_m_acyclic_models_chain_comparison

def complexOfFunctorMap {T C : Type*} [Category* T] [Category* C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} {F G : T ⥤ HomologicalComplex C c} (a : F ⟶ G) :
    complexOfFunctor F ⟶ complexOfFunctor G where
  f i := Functor.whiskerRight a (HomologicalComplex.eval C c i)
  comm' i j hij := by
    ext t
    exact (a.app t).comm i j

export Submission.Lib.AcyclicModelsCore
  (acyclic_mappingCone_of_quasiIso singular_lift_model_quasiIso)

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  (R : C) [Projective R]

/-- The lift, expressed as a transformation of complex-valued functors. -/
theorem natural_singular_lift_model_quasiIso
    {E F : TopCat.{0} ⥤ CochainComplex C ℤ} (q : E ⟶ F)
    (hq : ∀ n : ℕ, QuasiIso (q.app (SimplexCategory.toTop.obj ⦋n⦌)))
    (f : (((AlgebraicTopology.singularChainComplexFunctor C).obj R) ⋙
      ComplexShape.embeddingDownNat.extendFunctor C) ⟶ F) :
    ∃ g : (((AlgebraicTopology.singularChainComplexFunctor C).obj R) ⋙
      ComplexShape.embeddingDownNat.extendFunctor C) ⟶ E,
      ∀ X : TopCat, Nonempty (Homotopy (g.app X ≫ q.app X) (f.app X)) := by
  obtain ⟨g, ⟨h⟩⟩ := singular_lift_model_quasiIso R (complexOfFunctorMap q)
    hq (complexOfFunctorMap f)
  refine ⟨HomologicalComplex.complexOfFunctorsToFunctorToComplex.map g, fun X ↦ ?_⟩
  exact ⟨((evaluation TopCat C).obj X).mapHomotopy h⟩

end Submission.Obl.dsol_m_acyclic_models_chain_comparison
