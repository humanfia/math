-- Statement from this LOT tree, x0805/f608523 split; proof developed by x0748.
import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304FiniteLineExtension
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304FiniteLineExtension
open Submission.Lib.HS304SheafWitt
noncomputable section

theorem Submission.hs304_finite_constant_extension : ∀ (j : ℕ) (L : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X), (@id ((∀ X : Submission.Lib.HS304SheafWitt.TestSpace, CategoryTheory.ObjectProperty.IsTriangulated (L X).objects) → (∀ X : TopCat.{0}, CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)) → Prop) (fun [_U : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, CategoryTheory.ObjectProperty.IsTriangulated (L X).objects] [_I : ∀ X : TopCat.{0}, CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)] => ∀ D : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.Duality (Submission.Lib.HS304SheafWitt.LocalCategory (L X)), (∀ (X : Submission.Lib.HS304SheafWitt.TestSpace) (A B : (Submission.Lib.HS304SheafWitt.LocalCategory (L X))) (r : ℝ) (f : (Quiver.Hom (A) (B))), (D X).map (r • f) = r • (D X).map f) → (∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))), ∃ A : (D (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U)).Form, Nonempty (CategoryTheory.Iso ((Submission.Lib.HS304SheafWitt.localInclusion (L (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U))).obj A.obj) (Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U).top))) → ∃ (F : ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))), (CategoryTheory.Functor (FGModuleCat.{0} ℝ) ((Submission.Lib.HS304SheafWitt.LocalCategory (L (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U)))))) (comparison : ∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))), (CategoryTheory.Iso ((CategoryTheory.Functor.comp (Submission.Lib.HS304SheafWitt.finiteVectorDual) (F U))) ((CategoryTheory.Functor.comp ((F U).op) ((D (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U)).functor))))), Nonempty (∀ U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))), (CategoryTheory.Iso ((CategoryTheory.Functor.comp (F U) ((Submission.Lib.HS304SheafWitt.localInclusion (L (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U)))))) ((CategoryTheory.Functor.comp (CategoryTheory.forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)) (Submission.Lib.HS304SheafWitt.constantComplexFunctor (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U).top))))) ∧ (∀ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3)))) (V : FGModuleCat.{0} ℝ), (CategoryTheory.CategoryStruct.comp ((F U).map (Submission.Lib.HS304SheafWitt.finiteVectorBidual.app V).hom) (((comparison U).app (Opposite.op (Submission.Lib.HS304SheafWitt.finiteVectorDual.obj (Opposite.op V)))).hom)) = (CategoryTheory.CategoryStruct.comp (((D (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U)).eta ((F U).obj V)).hom) ((D (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U)).map ((comparison U).app (Opposite.op V)).hom)))) (fun X => (L X).triangulated) Submission.Lib.HS304SheafWitt.ambientLinear) := by
  intro j L
  dsimp only [id]
  intro D hD hline
  let A := fun U => Classical.choose (hline U)
  let e := fun U => Classical.choice (Classical.choose_spec (hline U))
  let C := fun U => localFiniteConstantDataOfLine
    (L (TestSpace.euclideanOpen (2 * j + 3) U))
    (D (TestSpace.euclideanOpen (2 * j + 3) U))
    (hD (TestSpace.euclideanOpen (2 * j + 3) U)) (A U) (e U)
  exact ⟨(fun U => (C U).functor), (fun U => (C U).comparison),
    ⟨(fun U => (C U).underlying)⟩, (fun U V => (C U).coherent V)⟩
end
