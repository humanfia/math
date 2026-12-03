import Submission.Obl.hs304_diagonal_additive_nerve_linearization.Native
set_option linter.unusedVariables false

/-!
# `Submission.hs304_diagonal_additive_nerve_linearization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_diagonal_additive_nerve_linearization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_diagonal_additive_nerve_linearization/`
belong to this obligation.
-/

open Submission.Obl.hs304_diagonal_additive_nerve_linearization in
theorem Submission.hs304_diagonal_additive_nerve_linearization : ∀ A : CategoryTheory.SimplicialObject (ModuleCat.{0} ℚ), ∃ B : CategoryTheory.SimplicialObject (ModuleCat.{0} ℚ), ∃ e : (∀ r : ℕ, (B.obj (Opposite.op (SimplexCategory.mk r))) ≃ₗ[ℚ] (Fin r → (A.obj (Opposite.op (SimplexCategory.mk r))))), Nonempty (CategoryTheory.Iso (CategoryTheory.Functor.comp B (CategoryTheory.forget (ModuleCat.{0} ℚ))) (CategoryTheory.Functor.comp (CategoryTheory.Functor.diag SimplexCategoryᵒᵖ) (CategoryTheory.Functor.uncurry.obj (CategoryTheory.Functor.comp A (CategoryTheory.Functor.comp (CategoryTheory.forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) (CategoryTheory.Functor.comp AddCommGrpCat.toCommGrp (CategoryTheory.Functor.comp (CategoryTheory.forget₂ CommGrpCat.{0} GrpCat.{0}) (CategoryTheory.Functor.comp (CategoryTheory.forget₂ GrpCat.{0} MonCat.{0}) (CategoryTheory.Functor.comp MonCat.toCat CategoryTheory.nerveFunctor))))))))) ∧ (∀ (m n : ℕ) (α : SimplexCategory.Hom (SimplexCategory.mk m) (SimplexCategory.mk n)) (x : (B.obj (Opposite.op (SimplexCategory.mk n)))) (i : Fin m), (e m) (B.map (Quiver.Hom.op α) x) i = Finset.sum (Finset.univ.filter (fun j : Fin n => (α.toOrderHom (Fin.castSucc i)).val ≤ j.val ∧ j.val < (α.toOrderHom (Fin.succ i)).val)) (fun j => A.map (Quiver.Hom.op α) ((e n) x j))) := by
  intro A
  refine ⟨bar A, fun r => LinearEquiv.refl ℚ _, ⟨underlyingIso A⟩, ?_⟩
  intro m n α x i
  exact liftedMap_formula A (Quiver.Hom.op α) x i
