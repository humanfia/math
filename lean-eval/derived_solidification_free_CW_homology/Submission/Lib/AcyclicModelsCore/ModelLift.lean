import Submission.Lib.AcyclicModelsCore.AcyclicModels

/-! Strict comparison lifts through morphisms which are quasi-isomorphisms on models. -/

noncomputable section

open CategoryTheory Limits CochainComplex Pretriangulated
open scoped Simplicial

namespace Submission.Lib.AcyclicModelsCore

theorem acyclic_mappingCone_of_quasiIso
    {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℤ} (q : K ⟶ L) [QuasiIso q] : (mappingCone q).Acyclic := by
  let := HasDerivedCategory.standard C
  have hZ : IsZero (DerivedCategory.Q.obj (mappingCone q)) :=
    Triangle.isZero₃_of_isIso₁ _ (DerivedCategory.mappingCone_triangle_distinguished q)
      (show IsIso (DerivedCategory.Q.map q) from inferInstance)
  intro n
  apply ((mappingCone q).exactAt_iff_isZero_homology n).mpr
  exact ((DerivedCategory.homologyFunctor C n).map_isZero hZ).of_iso
    ((DerivedCategory.homologyFunctorFactors C n).app (mappingCone q)).symm

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{0} C]
  (R : C) [Projective R]

set_option backward.isDefEq.respectTransparency false in
/-- A natural chain map from singular chains lifts up to a natural homotopy
through any morphism which is a quasi-isomorphism on every simplex model. -/
theorem singular_lift_model_quasiIso
    {E F : CochainComplex (TopCat.{0} ⥤ C) ℤ} (q : E ⟶ F)
    (hq : ∀ n : ℕ, QuasiIso
      ((((evaluation TopCat C).obj (SimplexCategory.toTop.obj ⦋n⦌)).mapHomologicalComplex
        (.up ℤ)).map q))
    (f : singularCochainOfFunctors R ⟶ F) :
    ∃ g : singularCochainOfFunctors R ⟶ E, Nonempty (Homotopy (g ≫ q) f) := by
  have hCone : ∀ n : ℕ,
      ((mappingCone q).asFunctor.obj (SimplexCategory.toTop.obj ⦋n⦌)).Acyclic := by
    intro n
    let ev := (evaluation TopCat C).obj (SimplexCategory.toTop.obj ⦋n⦌)
    have := hq n
    have h := acyclic_mappingCone_of_quasiIso ((ev.mapHomologicalComplex (.up ℤ)).map q)
    intro m
    exact (h m).of_iso (mappingCone.mapHomologicalComplexIso q ev).symm
  obtain ⟨h⟩ := singular_nullhomotopy_on_models R (mappingCone q) hCone
    (f ≫ mappingCone.inr q)
  have hw : (HomotopyCategory.quotient _ _).map f ≫ (mappingCone.triangleh q).mor₂ = 0 := by
    change (HomotopyCategory.quotient _ _).map f ≫
      (HomotopyCategory.quotient _ _).map (mappingCone.inr q) = 0
    rw [← Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ h, Functor.map_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ (mappingCone.triangleh q)
    (HomotopyCategory.mappingCone_triangleh_distinguished q)
    ((HomotopyCategory.quotient _ _).map f) hw
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [Functor.map_comp]
  exact hg.symm

end Submission.Lib.AcyclicModelsCore
