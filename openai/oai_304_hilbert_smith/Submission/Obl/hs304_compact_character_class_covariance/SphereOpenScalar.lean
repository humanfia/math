import Submission.Obl.hs304_compact_character_class_covariance.SpherePushRigidity

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance sphereOpenScalarChoice (X : TopCat.{0}) :
    HasDerivedCategory.{1} (RealSheaf X) := derivedChoice X
local instance sphereOpenScalarAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive :=
  sphereRigidityOpenAdditive i hi
local instance sphereOpenScalarExact {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).PreservesHomology :=
  sphereRigidityOpenExact i hi
local instance sphereOpenScalarLinear {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Linear ℝ :=
  sphereRigidityOpenLinear i hi

/-- The actual open restriction of every global sphere-push comparison
defect is scalar on every cohomology degree and every native source object. -/
theorem spherePush_open_naturalEnd_homology_scalar {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (N : TopCat.{0}) (i : N ⟶ Y.top) (hi : IsOpenEmbedding i)
    (θ : testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f)) (q : ℤ) :
    ∃ c : ℝ, ∀ A : TestCategory (TestSpace.sphere (2 * j + 3)).top,
      (DerivedCategory.Plus.homologyFunctor (RealSheaf N) q).map
          ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (θ.app A)) =
        c • 𝟙 ((DerivedCategory.Plus.homologyFunctor (RealSheaf N) q).obj
          ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.obj
            ((derivedPush (TopCat.ofHom f)).obj A.obj))) := by
  obtain ⟨c, hc⟩ := spherePush_naturalEnd_homology_scalar T Y f θ q
  exact ⟨c, fun A => exactDerived_homology_map_scalar (openModuleRestriction ℝ i hi)
    ((derivedPush (TopCat.ofHom f)).obj A.obj) q (θ.app A) c (hc A)⟩

/-- In particular, every punctured ambient projector commutes on
cohomology with that actual restricted global defect. -/
theorem spherePush_open_naturalEnd_homology_commutes {j : ℕ} (T : Geometry j)
    (Y : TestSpace) (f : C((TestSpace.sphere (2 * j + 3)).top, Y.top))
    (N : TopCat.{0}) (i : N ⟶ Y.top) (hi : IsOpenEmbedding i)
    (θ : testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f) ⟶
      testInclusion (TestSpace.sphere (2 * j + 3)).top ⋙ derivedPush (TopCat.ofHom f))
    (A : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (u : End ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.obj
      ((derivedPush (TopCat.ofHom f)).obj A.obj))) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf N) q).map
        ((openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (θ.app A) ≫ u) =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf N) q).map
        (u ≫ (openModuleRestriction ℝ i hi).rightDerivedFunctorPlus.map (θ.app A)) := by
  obtain ⟨c, hc⟩ := spherePush_open_naturalEnd_homology_scalar T Y f N i hi θ q
  rw [Functor.map_comp, Functor.map_comp, hc A, Linear.smul_comp, Linear.comp_smul]
  erw [Category.id_comp]

end
end Submission.Obl.hs304_compact_character_class_covariance
