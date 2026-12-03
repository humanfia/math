import Submission.Lib.HS304CharacterGeometry
import Submission.Obl.hs304_open_core_image_duality.SupportSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance supportDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance supportModulesDerived : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
local instance supportTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance supportTestT2 (X : TestSpace) : T2Space X.top := testT2 X
local instance supportLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The symmetric support condition is the actual compact-support condition:
the given local duality preserves the same closed bound. -/
theorem supportIn_iff_coreSupportIn {j : ℕ} (T : Geometry j) (X : TestSpace)
    (U : Opens X.top) (A : TestCategory X.top) :
    supportIn T X U A ↔ coreSupportIn X.top (U : Set X.top) A := by
  rw [coreSupportIn, ObjectProperty.inverseImage]
  rw [compactSupportIn_iff_cohomology]
  constructor
  · rintro ⟨K, hK, hKU, hA⟩
    exact ⟨K, hK, hKU, fun x hx r => (hA x hx r).1⟩
  · rintro ⟨K, hK, hKU, hA⟩
    have hD := dual_cohomology_supported T.localTheory T.duality
      T.inclusionDuality T.inclusionUnderlying X A K hK.isClosed hA
    exact ⟨K, hK, hKU, fun x hx r => ⟨hA x hx r, hD x hx r⟩⟩

/-- Shrinking the support neighborhood only strengthens its support condition. -/
theorem supportIn_mono {j : ℕ} (T : Geometry j) (X : TestSpace)
    {U V : Opens X.top} (hUV : U ≤ V) : supportIn T X U ≤ supportIn T X V := by
  rintro A ⟨K, hK, hKU, hA⟩
  exact ⟨K, hK, fun x hx => hUV (hKU hx), hA⟩

/-- Direct image takes the actual compact support bound into its compact image. -/
theorem push_supportIn {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (U : Opens X.top) (V : Opens Y.top)
    (hUV : Set.MapsTo g U V) (A : TestCategory X.top) (hA : supportIn T X U A) :
    supportIn T Y V ((T.push X Y g).functor.obj A) := by
  obtain ⟨K, hK, hKU, hA⟩ := hA
  rw [supportIn_iff_coreSupportIn, coreSupportIn, ObjectProperty.inverseImage]
  apply (compactSupportIn_iff_cohomology Y.top (V : Set Y.top) _).mpr
  refine ⟨g '' K, hK.image g.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hUV (hKU hx)
  · intro y hy r
    have hz := pushforward_cohomology_supported (K := ℝ) (TopCat.ofHom g) A.obj K hK
      (fun x hx r => (hA x hx r).1) y hy r
    let F := DerivedCategory.Plus.homologyFunctor (RealSheaf Y.top) r ⋙
      Submission.Lib.HS304SheafCharacters.sheafStalk (K := ℝ) y
    exact hz.of_iso (F.mapIso ((T.underlyingPush X Y g).app A))

/-- Bundle exactly the additive, shift and exactness fields already supplied by Geometry. -/
def geometryExactPush {j : ℕ} (T : Geometry j) (X Y : TestSpace) (g : C(X.top, Y.top)) :
    ExactDualityFunctor (T.duality X) (T.duality Y) where
  toDualityFunctor := T.push X Y g
  additive := T.pushAdditive X Y g
  commShift := T.pushShift X Y g
  distinguished := T.pushDistinguished X Y g
  comparisonShift := T.comparisonShift X Y g

end
end Submission.Obl.hs304_compact_character_class_covariance
