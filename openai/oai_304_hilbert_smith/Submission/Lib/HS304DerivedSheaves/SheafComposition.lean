-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304DerivedSheaves.DerivedComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Composition of actual bounded-below derived sheaf direct images. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory

variable (R : Type) [Ring R] {X Y Z : TopCat.{0}}

/-- Inverse images of open sets compose, hence so do ordinary direct images. -/
noncomputable def pushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙
      TopCat.Sheaf.pushforward (ModuleCat.{0} R) g ≅
        TopCat.Sheaf.pushforward (ModuleCat.{0} R) (f ≫ g) :=
  Iso.refl _

/-- The identity map has the identity direct image. -/
noncomputable def pushforwardIdIso (X : TopCat.{0}) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) (𝟙 X) ≅ 𝟭 (CoeffSheaf R X) :=
  Iso.refl _

variable [HasDerivedCategory.{1} (CoeffSheaf R X)]
  [HasDerivedCategory.{1} (CoeffSheaf R Y)] [HasDerivedCategory.{1} (CoeffSheaf R Z)]

/-- The comparison uses the canonical derived units. Direct image preserves
injectives, so their composite is a derived functor of the composite direct image. -/
noncomputable def derivedPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPushforward (R := R) (f ≫ g) ≅
      derivedPushforward (R := R) f ⋙ derivedPushforward (R := R) g :=
  derivedPlusNatIso (pushforwardCompIso R f g).symm ≪≫
    derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)

/-- The derived direct image of the identity is the identity. -/
noncomputable def derivedPushforwardIdIso :
    derivedPushforward (R := R) (𝟙 X) ≅ 𝟭 (DerivedSheaves (R := R) X) :=
  derivedPlusNatIso (pushforwardIdIso R X) ≪≫ derivedIdentityIso (CoeffSheaf R X)

end Submission.Lib.HS304DerivedSheaves
