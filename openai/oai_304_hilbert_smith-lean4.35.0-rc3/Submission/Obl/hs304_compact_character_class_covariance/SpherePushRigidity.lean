import Submission.Obl.hs304_compact_character_class_covariance.RestrictedGlobalComparison
import Submission.Obl.hs304_compact_character_class_covariance.SphereConstants
import Submission.Obl.hs304_compact_source_germ_calculus.GermFinal
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance sphereRigidityChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance sphereRigidityTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sphereRigidityT2 (X : TestSpace) : T2Space X.top := supportTestT2 X
local instance sphereRigidityCompact (j : ℕ) :
    CompactSpace (TestSpace.sphere (2 * j + 3)).top :=
  (Submission.Lib.HS304CharacterGeometry.sphereTest (2 * j + 3)).compact
local instance sphereRigidityConnected (j : ℕ) :
    PreconnectedSpace (TestSpace.sphere (2 * j + 3)).top := sourceSphere_preconnected j
local instance sphereRigidityOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl
local instance sphereRigidityOpenExact {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).PreservesHomology :=
  openRestriction_exact ℝ i hi
local instance sphereRigidityOpenLinear {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Linear ℝ where
  map_smul := by intros; rfl

/-- Every global comparison defect from the frozen sphere source acts
by a scalar on every cohomology degree and every native source object. -/
theorem spherePush_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (θ : testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f)) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).map (θ.app A) =
        c • 𝟙 ((DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q).obj
          ((derivedPush (TopCat.ofHom f)).obj A.obj)) :=
  corePush_naturalEnd_homology_scalar_of_germLocalization T
    (Submission.Obl.hs304_compact_source_germ_calculus.germLocalization j T)
    (TestSpace.sphere (2 * j + 3)) Y f f.continuous.isClosedMap q
    (T.orientation.obj⟦-q⟧) (shiftedOrientationSingleIso T q) θ

/-- Exact restrictions of arbitrary global sphere-push comparison isos
conjugate every local ambient endomorphism identically on cohomology. -/
theorem spherePush_exactRestriction_comparison_homology_conjugate_eq
    {j : ℕ} (T : Geometry j) (Y : TestSpace)
    (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (Z : TopCat.{0}) (J : RealSheaf Y.top ⥤ RealSheaf Z)
    [J.Additive] [J.PreservesHomology] [J.Linear ℝ]
    (G : TestCategory (TestSpace.sphere (2 * j + 3)).top ⥤ Ambient Y.top)
    (α β : testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f) ≅ G)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (u : End (J.rightDerivedFunctorPlus.obj ((derivedPush (TopCat.ofHom f)).obj A.obj)))
    (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q).map
        (J.rightDerivedFunctorPlus.map (α.app A).inv ≫ u ≫
          J.rightDerivedFunctorPlus.map (α.app A).hom) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q).map
        (J.rightDerivedFunctorPlus.map (β.app A).inv ≫ u ≫
          J.rightDerivedFunctorPlus.map (β.app A).hom) :=
  corePush_exactRestriction_comparison_homology_conjugate_eq T
    (Submission.Obl.hs304_compact_source_germ_calculus.germLocalization j T)
    (TestSpace.sphere (2 * j + 3)) Y f f.continuous.isClosedMap q
    (T.orientation.obj⟦-q⟧) (shiftedOrientationSingleIso T q) Z J G α β A u

/-- The literal actual open-restriction specialization used for punctured
projectors; no extension of the local endomorphism is needed. -/
theorem spherePush_open_comparison_homology_conjugate_eq
    {j : ℕ} (T : Geometry j) (Y : TestSpace)
    (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (N : TopCat.{0}) (i : N ⟶ Y.top) (hi : IsOpenEmbedding i)
    (G : TestCategory (TestSpace.sphere (2 * j + 3)).top ⥤ Ambient Y.top)
    (α β : testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f) ≅ G)
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (u : End ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.obj
      ((derivedPush (TopCat.ofHom f)).obj A.obj))) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf N) q).map
        ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (α.app A).inv ≫ u ≫
          (openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (α.app A).hom) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf N) q).map
        ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (β.app A).inv ≫ u ≫
          (openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (β.app A).hom) :=
  spherePush_exactRestriction_comparison_homology_conjugate_eq T Y f N
    (openModuleRestriction ℝ i hi) G α β A u q

end
end Submission.Obl.hs304_compact_character_class_covariance
