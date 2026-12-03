-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.ExactDerived

/-! Exact derived functors compute cohomology by the original exact functor. -/

namespace Submission.Lib.HS304ProperSheaves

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

end Submission.Lib.HS304ProperSheaves
