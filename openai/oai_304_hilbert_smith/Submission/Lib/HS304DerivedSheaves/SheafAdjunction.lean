-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Inverse images compose by uniqueness of their actual adjunctions. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory

variable (R : Type) [Ring R] {X Y Z : TopCat.{0}}

/-- Ordinary inverse-image composition follows from direct-image composition. -/
noncomputable def pullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    TopCat.Sheaf.pullback (ModuleCat.{0} R) (f ≫ g) ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} R) g ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} R) f :=
  Adjunction.leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) (f ≫ g)).ofNatIsoRight
      (pushforwardCompIso R f g).symm)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) g).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f))

variable [HasDerivedCategory.{1} (CoeffSheaf R X)]
  [HasDerivedCategory.{1} (CoeffSheaf R Y)] [HasDerivedCategory.{1} (CoeffSheaf R Z)]

/-- The derived inverse images compose with the canonical direct-image comparison. -/
noncomputable def derivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPullback (R := R) (f ≫ g) ≅
      derivedPullback (R := R) g ⋙ derivedPullback (R := R) f :=
  Adjunction.leftAdjointUniq
    ((derivedPullbackPushforwardAdjunction (R := R) (f ≫ g)).ofNatIsoRight
      (derivedPushforwardCompIso R f g))
    ((derivedPullbackPushforwardAdjunction (R := R) g).comp
      (derivedPullbackPushforwardAdjunction (R := R) f))

/-- The derived inverse image of the identity is the identity. -/
noncomputable def derivedPullbackIdIso :
    derivedPullback (R := R) (𝟙 X) ≅ 𝟭 (DerivedSheaves (R := R) X) :=
  Adjunction.leftAdjointUniq
    ((derivedPullbackPushforwardAdjunction (R := R) (𝟙 X)).ofNatIsoRight
      (derivedPushforwardIdIso R)) Adjunction.id

end Submission.Lib.HS304DerivedSheaves
