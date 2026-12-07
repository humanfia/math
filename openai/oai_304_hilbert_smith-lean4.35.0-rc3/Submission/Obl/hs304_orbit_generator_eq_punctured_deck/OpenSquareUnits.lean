-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 7ae386b5 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/OpenSquareUnits.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Deriving an ordinary square intertwines the two actual composite
cochain units. No identification with a separately chosen mate is needed. -/
theorem derivedSquareIso_hom_fac_cochain
    {A B C E : Type*} [Category* A] [Category* B] [Category* C] [Category* E]
    [Abelian A] [Abelian B] [Abelian C] [Abelian E]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [HasDerivedCategory E] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
    (F : A ⥤ B) (G : B ⥤ E) (H : A ⥤ C) (J : C ⥤ E)
    [F.Additive] [G.Additive] [H.Additive] [J.Additive]
    [F.PreservesInjectiveObjects] [H.PreservesInjectiveObjects]
    (e : F ⋙ G ≅ H ⋙ J) (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        ((derivedCompositionIso F G).symm ≪≫ derivedPlusNatIso e ≪≫
          derivedCompositionIso H J).hom.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map (e.hom.mapCochainComplexPlus.app K) ≫
      J.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj K) ≫
        J.rightDerivedFunctorPlus.map (H.rightDerivedFunctorPlusUnit.app K) := by
  rw [← Category.assoc, ← derivedCompositionIso_hom_fac_cochain F G K]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc]
  change (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      e.hom.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K) ≫
        (derivedCompositionIso H J).hom.app (DerivedCategory.Plus.Q.obj K) = _
  rw [← Category.assoc, NatTrans.rightDerivedFunctorPlus_fac_app,
    Category.assoc, derivedCompositionIso_hom_fac_cochain H J K]

local instance openSquareUnitsRestrictionAdditive (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) : (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

local instance openSquareUnitsRestrictionInjective (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).PreservesInjectiveObjects :=
  openRestriction_preservesInjectiveObjects R i hi

/-- The actual sectionwise open-base-change comparison respects the
canonical cochain units for every source complex. -/
theorem derivedPushforwardOpenSquareIso_hom_fac_cochain
    (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (X'.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y'.Sheaf (ModuleCat.{0} R))]
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} R))) :
    (openModuleRestriction R k hk).rightDerivedFunctorPlusUnit.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).mapCochainComplexPlus.obj K) ≫
      (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app K) ≫
      (derivedPushforwardOpenSquareIso R f g i k hi hk sq).hom.app
        (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map
        ((pushforwardOpenSquareIso R f g i k hi hk sq).hom.mapCochainComplexPlus.app K) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlusUnit.app
        ((openModuleRestriction R i hi).mapCochainComplexPlus.obj K) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlus.map
        ((openModuleRestriction R i hi).rightDerivedFunctorPlusUnit.app K) :=
  derivedSquareIso_hom_fac_cochain _ _ _ _
    (pushforwardOpenSquareIso R f g i k hi hk sq) K

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
