-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/ExactDerivedHomology.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/ExactDerivedHomology.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.ExactDerived

/-! Exact derived functors compute cohomology by the original exact functor. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- An exact functor commutes with every cohomology object of its actual
bounded-below right derived functor. -/
def exactDerivedHomologyObjIso (A : DerivedCategory.Plus C) (n : ℤ) :
    F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj A) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj A) := by
  let I := (DerivedCategory.Plus.Qh (C := C)).objPreimage A
  let L := (HomotopyCategory.Plus.quotient C).objPreimage I
  let e : DerivedCategory.Plus.Q.obj L ≅ A :=
    ((DerivedCategory.Plus.quotientCompQhIso C).app L).symm ≪≫
      (DerivedCategory.Plus.Qh (C := C)).mapIso
        ((HomotopyCategory.Plus.quotient C).objObjPreimageIso I) ≪≫
      (DerivedCategory.Plus.Qh (C := C)).objObjPreimageIso A
  exact F.mapIso ((DerivedCategory.Plus.homologyFunctor C n).mapIso e.symm) ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C n).app L.obj) ≪≫
    ((L.obj.sc n).mapHomologyIso F).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors D n).app
      (F.mapCochainComplexPlus.obj L).obj).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app L)) ≪≫
    (DerivedCategory.Plus.homologyFunctor D n).mapIso (F.rightDerivedFunctorPlus.mapIso e)

/-- Vanishing of an exact derived image implies vanishing of the ordinary
exact image of every cohomology object. -/
theorem exact_image_homology_isZero_of_derived_isZero
    (A : DerivedCategory.Plus C) (hA : IsZero (F.rightDerivedFunctorPlus.obj A)) (n : ℤ) :
    IsZero (F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj A)) :=
  IsZero.of_iso ((DerivedCategory.Plus.homologyFunctor D n).map_isZero hA)
    (exactDerivedHomologyObjIso F A n)

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
