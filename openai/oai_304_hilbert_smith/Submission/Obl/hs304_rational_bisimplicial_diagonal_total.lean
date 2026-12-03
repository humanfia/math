import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.EilenbergZilber

/-!
# Rational homology of a bisimplicial diagonal

Adapted from: here:o054, session x0396, commits through 1a2a9f2.
The acyclic-model construction gives the stronger natural chain homotopy
comparison; this theorem takes its homology in the frozen interface.
-/

theorem Submission.hs304_rational_bisimplicial_diagonal_total : ∀ (X : CategoryTheory.SimplicialObject SSet.{0}) (q : ℕ), Nonempty (((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Functor.diag SimplexCategoryᵒᵖ) (CategoryTheory.Functor.uncurry.obj X))).homology q) ≃ₗ[ℚ] ((HomologicalComplex₂.total ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj (CategoryTheory.Functor.comp X ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)))) (ComplexShape.down ℕ)).homology q)) := by
  intro X q
  exact ⟨Submission.Obl.hs304_rational_bisimplicial_diagonal_total.EilenbergZilber.curriedHomologyEquiv ℚ X q⟩
