import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_sphere_pairing_symmetry.Symmetry
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_sphere_pairing_symmetry`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_sphere_pairing_symmetry`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_sphere_pairing_symmetry/`
belong to this obligation.
-/

theorem Submission.hs304_local_sphere_pairing_symmetry : ∀ (j : ℕ) (L : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X) (M : Submission.Lib.HS304SheafWitt.LocalTheory j L) (A : Submission.Lib.HS304SheafWitt.LocalCategory (L (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)))), (@id (((L (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).objects.IsTriangulated) → Prop) (fun [_inst : (L (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).objects.IsTriangulated] => ((Submission.Lib.HS304SheafWitt.localInclusion (L (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)))).obj A ≅ Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top) → (∀ (X : TopCat.{0}) [ConnectedSpace X], (@id ((CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)) → Prop) (fun [_inst : CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)] => ∀ (f : Submission.Lib.HS304SheafWitt.realConstantComplex X ⟶ Submission.Lib.HS304SheafWitt.realConstantComplex X), ∃ c : ℝ, f = c • CategoryTheory.CategoryStruct.id (Submission.Lib.HS304SheafWitt.realConstantComplex X)) (Submission.Lib.HS304SheafWitt.ambientLinear X))) → ∀ (p : A ≅ (M.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).obj A), p.hom = CategoryTheory.CategoryStruct.comp ((M.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).eta A).hom ((M.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).map p.hom)) (L (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).triangulated) := by
  intro j L M A a H p
  exact Submission.Obl.hs304_local_sphere_pairing_symmetry.spherePairing_symmetric
    (fun X _ f => H X f) j L M A a p
