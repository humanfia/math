import Submission.Obl.hs304_compact_character_class_covariance.Support
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304ProperSheaves.ExactDerivedHomologyNatIso

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_open_core_image_duality
open Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance fiberDenomChoice (X : TopCat.{0}) : HasDerivedCategory.{1} (RealSheaf X) :=
  derivedChoice X
local instance fiberDenomRawChoice (X : Type) [TopologicalSpace X] :
    HasDerivedCategory.{1}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of X)
local instance fiberDenomModules : HasDerivedCategory.{1} (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _
local instance fiberDenomTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance fiberDenomT2 (X : TestSpace) : T2Space X.top := supportTestT2 X

/-- The actual derived direct image followed by the actual derived stalk. -/
def coreDerivedPushStalk (X Y : TestSpace) (f : C(X.top, Y.top)) (y : Y.top) :
    TestCategory X.top ⥤ DerivedCategory.Plus (ModuleCat.{0} ℝ) :=
  testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
    (Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y).rightDerivedFunctorPlus

local instance fiberPushStalkCommShift (X Y : TestSpace) (f : C(X.top, Y.top)) (y : Y.top) :
    (coreDerivedPushStalk X Y f y).CommShift ℤ := by
  dsimp only [coreDerivedPushStalk, derivedPush]
  infer_instance

local instance fiberPushStalkTriangulated (X Y : TestSpace) (f : C(X.top, Y.top)) (y : Y.top) :
    (coreDerivedPushStalk X Y f y).IsTriangulated := by
  dsimp only [coreDerivedPushStalk, derivedPush]
  infer_instance

/-- A compact open-support cone missing the fiber is killed by the actual
derived stalk of pushforward, so every such denominator becomes invertible. -/
theorem coreDerivedPushStalk_inverts_openSupport (X U Y : TestSpace)
    (i : C(U.top, X.top)) (f : C(X.top, Y.top)) (y : Y.top)
    (hy : ∀ u : U.top, f (i u) ≠ y) :
    (openSupport X U i).trW.IsInvertedBy (coreDerivedPushStalk X Y f y) := by
  intro A B s hs
  obtain ⟨E, g, h, hT, hE⟩ := hs
  obtain ⟨K, hK, hE⟩ := hE
  have himage : y ∉ f '' (i '' K) := by
    rintro ⟨x, ⟨u, hu, rfl⟩, hfu⟩
    exact hy u hfu
  let S := Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
  let Z := (derivedPush (TopCat.ofHom f)).obj E.obj
  have hz : IsZero (S.rightDerivedFunctorPlus.obj Z) := by
    apply (AmbientSupport.exactDerived_isZero_iff_image_homology S Z).mpr
    intro r
    exact pushforward_cohomology_supported (K := ℝ) (TopCat.ofHom f) E.obj
      (i '' K) (hK.image i.continuous) hE y himage r
  have hTD := (coreDerivedPushStalk X Y f y).map_distinguished (Triangle.mk s g h) hT
  exact (((coreDerivedPushStalk X Y f y).mapTriangle.obj (Triangle.mk s g h)).isZero₃_iff_isIso₁ hTD).mp hz

/-- The same denominators are invertible on every cohomology stalk of the
actual derived pushforward. -/
theorem cohomologyStalkPush_inverts_openSupport (X U Y : TestSpace)
    (i : C(U.top, X.top)) (f : C(X.top, Y.top)) (y : Y.top)
    (hy : ∀ u : U.top, f (i u) ≠ y) (q : ℤ) :
    (openSupport X U i).trW.IsInvertedBy
      (testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) q ⋙
        Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y) := by
  intro A B s hs
  haveI := coreDerivedPushStalk_inverts_openSupport X U Y i f y hy s hs
  let S := Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℝ) q
  have h : IsIso ((coreDerivedPushStalk X Y f y ⋙ H).map s) := by
    change IsIso (H.map ((coreDerivedPushStalk X Y f y).map s))
    infer_instance
  let e := Functor.isoWhiskerLeft (testInclusion X.top ⋙ derivedPush (TopCat.ofHom f))
    (exactDerivedHomologyNatIso S q)
  exact (NatIso.isIso_map_iff e s).mp h

end
end Submission.Obl.hs304_compact_character_class_covariance
