import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_doldkan_bar_delooping_comparison.BarComparison
import Submission.Obl.hs304_doldkan_bar_delooping_comparison.NativeBridge
set_option linter.unusedVariables false

/-!
# `Submission.hs304_doldkan_bar_delooping_comparison`

The homogeneous bar short exact sequence computes the normalized homology of
the concrete diagonal bar. Rational projectivity and Dold--Kan fullness turn
this computation into a homotopy equivalence on free rational chains.
The final native nerve isomorphism identifies the concrete model with the
fully expanded categorical nerve in the statement.
-/

open CategoryTheory Submission.Obl.hs304_doldkan_bar_delooping_comparison

theorem Submission.hs304_doldkan_bar_delooping_comparison : ∀ (n q : ℕ), Nonempty (((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (n + 1)).obj (ModuleCat.of ℚ ℚ))) (CategoryTheory.forget (ModuleCat.{0} ℚ)))).homology (q)) ≃ₗ[ℚ] ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Functor.diag SimplexCategoryᵒᵖ) (CategoryTheory.Functor.uncurry.obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (n)).obj (ModuleCat.of ℚ ℚ))) (CategoryTheory.Functor.comp (CategoryTheory.forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) (CategoryTheory.Functor.comp AddCommGrpCat.toCommGrp (CategoryTheory.Functor.comp (CategoryTheory.forget₂ CommGrpCat.{0} GrpCat.{0}) (CategoryTheory.Functor.comp (CategoryTheory.forget₂ GrpCat.{0} MonCat.{0}) (CategoryTheory.Functor.comp MonCat.toCat CategoryTheory.nerveFunctor))))))))).homology (q))) := by
  intro n q
  exact ⟨(concreteBarComparison n q).trans
    (((SSet.homologyFunctor (C := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) q).mapIso
      (NativeBridge.nativeBarIso (rationalModel n))).toLinearEquiv)⟩
