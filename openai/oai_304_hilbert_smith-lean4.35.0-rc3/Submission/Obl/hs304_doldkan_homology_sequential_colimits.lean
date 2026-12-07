import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_doldkan_homology_sequential_colimits.SimplicialColimits
set_option linter.unusedVariables false

/-!
# Sequential colimits of rational homology of Dold–Kan models

Single complexes and the inverse Dold–Kan equivalence preserve colimits.
Forgetting abelian groups preserves filtered colimits, as does its degreewise
extension to simplicial objects. Simplicial chains preserve colimits, and exact
filtered colimits of rational modules commute with homology.
-/

open Submission.Obl.hs304_doldkan_homology_sequential_colimits

theorem Submission.hs304_doldkan_homology_sequential_colimits : ∀ (n q : ℕ), CategoryTheory.Limits.PreservesColimitsOfShape ℕ (CategoryTheory.Functor.comp (CategoryTheory.Functor.comp (CategoryTheory.Functor.comp (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n) CategoryTheory.Abelian.DoldKan.Γ) ((CategoryTheory.Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{0} (Type 0)).obj (CategoryTheory.forget AddCommGrpCat.{0}))) (SSet.homologyFunctor (ModuleCat.of ℚ ℚ) q)) := by
  intro n q
  let _ : CategoryTheory.Limits.PreservesColimitsOfShape ℕ
      (CategoryTheory.Abelian.DoldKan.Γ (A := AddCommGrpCat.{0})) := by
    change CategoryTheory.Limits.PreservesColimitsOfShape ℕ
      (CategoryTheory.Abelian.DoldKan.equivalence (A := AddCommGrpCat.{0})).inverse
    infer_instance
  let _ := simplicialHomologyPreservesColimits (J := ℕ) (ModuleCat.of ℚ ℚ) q
  infer_instance
