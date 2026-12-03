import Mathlib
import ChallengeDeps
import Submission.Lib.HS304RegularLocalWitt
import Submission.Obl.hs304_germ_isometry_witt_descent.Descent
set_option linter.unusedVariables false

/-!
# Germ isometries in the open-support quotient

The chart isometry gives an actual isometry after the specified exact
localization, hence equality by the native Witt isometry relation.
-/

theorem Submission.hs304_germ_isometry_witt_descent : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) [_tri : ∀ X : TopCat.{0}, (Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_localTri : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, (T.localData X).objects.IsTriangulated], Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (center : EuclideanSpace ℝ (Fin (2 * j + 3))) (radius : ℝ), 0 < radius → match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball center radius, Metric.isOpen_ball⟩ with | N => ∀ (k : C(N.top, (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k) (U : Submission.Lib.HS304SheafWitt.TestSpace) (i : C(U.top, (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top)) (hi : Topology.IsOpenEmbedding i), (Set.range i)ᶜ ⊆ Set.range k → ∀ (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)) U i).trW → ∀ (A B : (T.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).Form), Nonempty (((Submission.Lib.HS304RegularLocalWitt.restriction T N k hk).mapForm A).Isometry ((Submission.Lib.HS304RegularLocalWitt.restriction T N k hk).mapForm B)) → Submission.Lib.HS304SheafWitt.wittClass D (F.toDualityFunctor.mapForm A) = Submission.Lib.HS304SheafWitt.wittClass D (F.toDualityFunctor.mapForm B) := by
  intro j T _tri _localTri hG center radius hr
  dsimp only
  intro k hk U i hi hcover C _cat _pre _shift _zero _add _pretri _bip D hD F hF A B he
  obtain ⟨e⟩ := he
  exact Submission.Lib.HS304SemialgebraicWitt.nativeWittClass_isometry D
    (Classical.choice
      (Submission.Obl.hs304_germ_isometry_witt_descent.isometry_descent
        T hG _ U i hi _ k hk hcover D F hF A B e))
