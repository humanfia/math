import Submission.Obl.hs304_sheet_projector_conjugacy.LocalIsometry
import Submission.Obl.hs304_compact_source_germ_calculus.Extension

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology

noncomputable section

local instance supportedMorphismDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance supportedMorphismTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance supportedMorphismRestrictionAdditive {X : TopCat.{0}} (V : Opens X) :
    (topologicalRestriction ℝ V).Additive := ⟨by intros; rfl⟩

/-- Restriction detects all maps out of an object supported in that open,
including maps between objects with higher derived cohomology. -/
theorem local_hom_ext_of_supported_source {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    {X : TestSpace} {A B : LocalCategory (L X)} (V : Opens X.top) (S : Set X.top)
    (hSV : S ⊆ V)
    (hA : Submission.Obl.hs304_compact_source_germ_calculus.SupportedIn X.top A.obj S)
    (f g : A ⟶ B)
    (h : (M.restrict X (openSpace X V) (localOpenInclusion X V)
        (localOpenInclusion_open X V)).functor.map f =
      (M.restrict X (openSpace X V) (localOpenInclusion X V)
        (localOpenInclusion_open X V)).functor.map g) : f = g := by
  let I := localInclusion (L X)
  let Y := openSpace X V
  let i := localOpenInclusion X V
  let hi := localOpenInclusion_open X V
  let R := M.ambientRestriction X Y i hi
  let η := M.restrictionUnderlying X Y i hi
  have ha : R.functor.map (I.map f) = R.functor.map (I.map g) := by
    apply (cancel_epi (η.hom.app A)).mp
    exact (η.hom.naturality f).symm.trans
      ((congrArg (fun q => (localInclusion (L Y)).map q ≫ η.hom.app B) h).trans
        (η.hom.naturality g))
  let δ : R.functor ≅ (topologicalRestriction ℝ V).rightDerivedFunctorPlus :=
    Submission.Obl.hs304_open_core_image_duality.openRestrictionCanonicalIso i hi R
  have hb : (topologicalRestriction ℝ V).rightDerivedFunctorPlus.map (I.map f) =
      (topologicalRestriction ℝ V).rightDerivedFunctorPlus.map (I.map g) := by
    apply (cancel_epi (δ.hom.app (I.obj A))).mp
    exact (δ.hom.naturality (I.map f)).symm.trans
      ((congrArg (fun q => q ≫ δ.hom.app (I.obj B)) ha).trans
        (δ.hom.naturality (I.map g)))
  have hs : S ⊆ Set.range (openInclusion V) := fun x hx => ⟨⟨x, hSV hx⟩, rfl⟩
  apply I.map_injective
  apply (Submission.Obl.hs304_compact_source_germ_calculus.derivedRestriction_map_bijective
    (openInclusion V) (openInclusion_isOpenEmbedding V) (I.obj A) (I.obj B) S hs hA).1
  exact hb

end
end Submission.Obl.hs304_sheet_projector_conjugacy
