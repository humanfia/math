-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 6f312678 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedOpenSquareConstants.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedSingleSquare
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.OpenSquareConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304SheetGeometry
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance derivedSquareConstantRestrictionAdditive (R : Type) [Ring R]
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

local instance derivedSquareConstantRestrictionInjective (R : Type) [Ring R]
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).PreservesInjectiveObjects :=
  openRestriction_preservesInjectiveObjects R i hi

local instance derivedSquareConstantRestrictionExact (R : Type) [Ring R]
    {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).PreservesHomology := openRestriction_exact R i hi

/-- The accepted exact-single comparison followed by the adjunction-
normalized restriction of the actual coefficient sheaf. -/
def squareConstantRestrictionIso (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} [HasDerivedCategory.{1} (CoeffSheaf R X)]
    [HasDerivedCategory.{1} (CoeffSheaf R Y)] (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).obj
          (constantModuleSheaf R A Y)) ≅
      (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
        (constantModuleSheaf R A X) :=
  exactDerivedSingleIso (openModuleRestriction R i hi) 0 (constantModuleSheaf R A Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).mapIso
      ((openConstantIso R i hi).app A)

/-- The actual canonical derived constant map is compatible with the
actual sectionwise open base change and coefficient-one restriction.
No exactness of either direct image is assumed. -/
theorem canonicalConstantDerivedPush_openSquare
    (R : Type) [Ring R] (A : ModuleCat.{0} R) {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    [HasDerivedCategory.{1} (CoeffSheaf R X')] [HasDerivedCategory.{1} (CoeffSheaf R Y')]
    (f : X ⟶ Y) (g : X' ⟶ Y') (i : X' ⟶ X) (k : Y' ⟶ Y)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (sq : IsPullback i g f k) :
    (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
        (canonicalConstantDerivedPush R A f) ≫
      (derivedPushforwardOpenSquareIso R f g i k hi hk sq).hom.app
        ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
          (constantModuleSheaf R A X)) ≫
      (derivedPushforward (R := R) g).map (squareConstantRestrictionIso R A i hi).hom =
    (squareConstantRestrictionIso R A k hk).hom ≫ canonicalConstantDerivedPush R A g := by
  have h := squareSingleUnit_coefficients
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) (openModuleRestriction R k hk)
    (openModuleRestriction R i hi) (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)
    (pushforwardOpenSquareIso R f g i k hi hk sq) 0
    (constantModuleSheaf R A X) (constantModuleSheaf R A Y)
    (constantModuleSheaf R A X') (constantModuleSheaf R A Y')
    (constantModulePush R A f) (constantModulePush R A g)
    ((openConstantIso R k hk).app A) ((openConstantIso R i hi).app A)
    (constantModulePush_openSquare R A f g i k hi hk sq)
  simpa only [squareSingleUnit_push, squareConstantRestrictionIso,
    canonicalConstantDerivedPush, derivedPushforwardOpenSquareIso, derivedPushforward] using h

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
