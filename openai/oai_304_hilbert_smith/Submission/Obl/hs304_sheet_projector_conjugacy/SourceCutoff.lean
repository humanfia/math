import Submission.Obl.hs304_sheet_projector_conjugacy.SourcePhase
import Submission.Obl.hs304_sheet_projector_conjugacy.SupportedRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304SheetGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance sourceCutoffDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sourceCutoffTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance sourceCutoffTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- An outgoing map from a supported object sees just the constant phase on
the open set containing that support. -/
theorem sourceCircleIso_eq_const_after_supported_map {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) (z : Circle)
    (V : Opens (openSpace (TestSpace.sphere (2 * j + 3)) U).top)
    (hu : ∀ x ∈ V, u x = z)
    {B : LocalCategory (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))}
    (S : Set (openSpace (TestSpace.sphere (2 * j + 3)) U).top) (hSV : S ⊆ V)
    (hB : SupportedIn _ B.obj S) (f : B ⟶ (sourceForm T U).obj) :
    f ≫ (sourceCircleIso T U u).hom =
      f ≫ (sourceCircleIso T U (LocallyConstant.const U z)).hom := by
  apply local_hom_ext_of_supported_source T.localTheory V S hSV hB
  simp only [CategoryTheory.Functor.map_comp]
  exact congrArg (fun q =>
    (T.localTheory.restrict _ _ (localOpenInclusion _ V)
      (localOpenInclusion_open _ V)).functor.map f ≫ q)
    (nativeRestriction_eq_of_coefficientRestriction T.localTheory
      (sourceCoefficientIso T U) _ _ _ _
      (sourceCircleIso_coefficient T U u)
      (sourceCircleIso_coefficient T U (LocallyConstant.const U z)) V
      (realMultiplier_eq_on_open
        (openSpace (TestSpace.sphere (2 * j + 3)) U).top u z V hu))

/-- Source inclusion followed by the specified native open restriction. -/
def sourceNativeRestriction {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) :=
  (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).functor ⋙
    (T.localTheory.restrict (TestSpace.sphere (2 * j + 3))
      (openSpace (TestSpace.sphere (2 * j + 3)) U) (sourceInclusion U)
      (sourceInclusion_open U)).functor

theorem sourceNativeRestriction_additive {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) :
    (sourceNativeRestriction T U).Additive := by
  letI := (T.inclusionDuality (TestSpace.sphere (2 * j + 3))).additive
  letI := (T.localTheory.restrict (TestSpace.sphere (2 * j + 3))
    (openSpace (TestSpace.sphere (2 * j + 3)) U) (sourceInclusion U)
    (sourceInclusion_open U)).additive
  dsimp [sourceNativeRestriction]
  infer_instance

/-- A constant source multiplier is the image of the global circle matrix. -/
theorem sourceCircleIso_const_global {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (z : Circle) :
    (sourceCircleIso T U (LocallyConstant.const U z)).hom =
      (sourceNativeRestriction T U).map (objectCircle T.orientation.obj z) := by
  rw [sourceCircleIso_const_hom]
  rfl

/-- Every doubled cutoff map whose support lies in one phase piece
intertwines the literal source multiplier with a global constant matrix. -/
theorem sourceCutoff_intertwining {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) (z : Circle)
    (V : Opens (openSpace (TestSpace.sphere (2 * j + 3)) U).top)
    (hu : ∀ x ∈ V, u x = z)
    (B : TestCategory (TestSpace.sphere (2 * j + 3)).top)
    (S : Set (TestSpace.sphere (2 * j + 3)).top)
    (hSV : (sourceInclusion U) ⁻¹' S ⊆ V) (hB : SupportedIn _ B.obj S)
    (f : B ⟶ T.orientation.obj) :
    (sourceNativeRestriction T U).map (objectCircle B z) ≫
        (sourceNativeRestriction T U).map (biprod.map f f) =
      (sourceNativeRestriction T U).map (biprod.map f f) ≫
        (sourceCircleIso T U u).hom := by
  let X := TestSpace.sphere (2 * j + 3)
  let Y := openSpace X U
  let G := sourceNativeRestriction T U
  letI : G.Additive := sourceNativeRestriction_additive T U
  have hI : SupportedIn X.top
      (((T.inclusionDuality X).functor.obj B).obj) S :=
    hB.of_iso ((localInclusion (T.localData X)).mapIso
      ((T.inclusionUnderlying X).app B).symm)
  have hG : SupportedIn Y.top (G.obj B).obj ((sourceInclusion U) ⁻¹' S) :=
    nativeRestriction_supported T.localTheory (sourceInclusion U) (sourceInclusion_open U)
      ((T.inclusionDuality X).functor.obj B) S hI
  have hd : SupportedIn Y.top (G.obj (B ⊞ B)).obj ((sourceInclusion U) ⁻¹' S) :=
    supportedIn_additive_double (G ⋙ localInclusion (T.localData Y)) B _ hG
  have hc := sourceCircleIso_eq_const_after_supported_map T U u z V hu
    ((sourceInclusion U) ⁻¹' S) hSV hd (G.map (biprod.map f f))
  calc
    _ = G.map (biprod.map f f) ≫ G.map (objectCircle T.orientation.obj z) := by
      simpa only [CategoryTheory.Functor.map_comp] using
        (congrArg G.map (objectCircle_naturality f z)).symm
    _ = G.map (biprod.map f f) ≫
        (sourceCircleIso T U (LocallyConstant.const U z)).hom := by
      rw [sourceCircleIso_const_global]
    _ = _ := hc.symm

end
end Submission.Obl.hs304_sheet_projector_conjugacy
