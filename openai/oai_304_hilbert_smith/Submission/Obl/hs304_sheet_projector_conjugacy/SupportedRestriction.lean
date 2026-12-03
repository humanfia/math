import Submission.Obl.hs304_sheet_projector_conjugacy.SupportedMorphisms
import Submission.Obl.hs304_sheet_projector_conjugacy.CutoffMatrices

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance supportedRestrictionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance supportedRestrictionTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance supportedRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi

/-- The support of an actual native open restriction lies in the inverse image
of the original support. -/
theorem nativeRestriction_supported {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X U : TestSpace} (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (A : LocalCategory (L X)) (S : Set X.top) (hA : SupportedIn X.top A.obj S) :
    SupportedIn U.top ((M.restrict X U i hi).functor.obj A).obj (i ⁻¹' S) := by
  let H := M.ambientRestriction X U i hi
  let e : ((M.restrict X U i hi).functor.obj A).obj ≅
      (derivedRestriction (TopCat.ofHom i) hi).obj A.obj :=
    (M.restrictionUnderlying X U i hi).app A ≪≫
      (Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso i hi H).app A.obj
  intro x hx r
  exact ((stalkZero_derivedRestriction_iff (TopCat.ofHom i) hi A.obj x r).2
    (hA (i x) hx r)).of_iso e.symm

/-- An additive image of a doubled supported object has the same support. -/
theorem supportedIn_additive_double {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {X : TopCat.{0}} (F : C ⥤ Ambient X) [F.Additive]
    (A : C) (S : Set X) (hA : SupportedIn X (F.obj A) S) :
    SupportedIn X (F.obj (A ⊞ A)) S := by
  intro x hx r
  let H := F ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X) r ⋙
    TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  letI : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
  have h : IsZero (H.obj A) := hA x hx r
  have hz : IsZero (H.obj A ⊞ H.obj A) := (biprod_isZero_iff _ _).2 ⟨h, h⟩
  exact hz.of_iso (H.mapBiprod A A)

end
end Submission.Obl.hs304_sheet_projector_conjugacy
