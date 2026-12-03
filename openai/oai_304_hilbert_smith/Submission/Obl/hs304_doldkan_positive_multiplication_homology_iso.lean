import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso.ReducedPowerDifferences
set_option linter.unusedVariables false

open Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso

/-!
# `Submission.hs304_doldkan_positive_multiplication_homology_iso`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_doldkan_positive_multiplication_homology_iso/`
belong to this obligation.
-/

theorem Submission.hs304_doldkan_positive_multiplication_homology_iso : ∀ (n m q : ℕ), 0 < n → 0 < m → CategoryTheory.IsIso ((CategoryTheory.Functor.comp (CategoryTheory.Functor.comp (CategoryTheory.Functor.comp (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n) CategoryTheory.Abelian.DoldKan.Γ) ((CategoryTheory.Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{0} (Type 0)).obj (CategoryTheory.forget AddCommGrpCat.{0}))) (SSet.homologyFunctor (ModuleCat.of ℚ ℚ) q)).map (m • CategoryTheory.CategoryStruct.id (AddCommGrpCat.of ℤ))) := by
  intro n m q hn hm
  exact integralPower_isIso_of_vanishing_differences n q q
    (fun r hr => integralModel_homology_power_differences n hn q r hr) hm
