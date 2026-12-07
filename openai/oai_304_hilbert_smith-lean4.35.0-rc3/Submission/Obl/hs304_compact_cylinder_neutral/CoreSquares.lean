import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance coreSquaresDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y

/-- Ordinary ambient square comparisons restrict to the fixed full cores.
This generalizes x0831's CoreBaseChange.corePullbackPushforwardIso in this
obligation to operations such as the shifted relative interval. -/
def coreSquareIso (K X W Z : TestSpace)
    (F : TestCategory K.top ⥤ TestCategory X.top)
    (G : TestCategory W.top ⥤ TestCategory Z.top)
    (H : TestCategory X.top ⥤ TestCategory Z.top)
    (H' : TestCategory K.top ⥤ TestCategory W.top)
    (Fa : Ambient K.top ⥤ Ambient X.top)
    (Ga : Ambient W.top ⥤ Ambient Z.top)
    (Ha : Ambient X.top ⥤ Ambient Z.top)
    (Ha' : Ambient K.top ⥤ Ambient W.top)
    (αF : F ⋙ testInclusion X.top ≅ testInclusion K.top ⋙ Fa)
    (αG : G ⋙ testInclusion Z.top ≅ testInclusion W.top ⋙ Ga)
    (αH : H ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ Ha)
    (αH' : H' ⋙ testInclusion W.top ≅ testInclusion K.top ⋙ Ha')
    (bc : Fa ⋙ Ha ≅ Ha' ⋙ Ga) : F ⋙ H ≅ H' ⋙ G :=
  ((Functor.FullyFaithful.ofFullyFaithful (testInclusion Z.top)).whiskeringRight
      (TestCategory K.top)).preimageIso
    (Functor.associator F H (testInclusion Z.top) ≪≫
      Functor.isoWhiskerLeft F αH ≪≫
      (Functor.associator F (testInclusion X.top) Ha).symm ≪≫
      Functor.isoWhiskerRight αF Ha ≪≫
      Functor.associator (testInclusion K.top) Fa Ha ≪≫
      Functor.isoWhiskerLeft (testInclusion K.top) bc ≪≫
      (Functor.associator (testInclusion K.top) Ha' Ga).symm ≪≫
      Functor.isoWhiskerRight αH'.symm Ga ≪≫
      Functor.associator H' (testInclusion W.top) Ga ≪≫
      Functor.isoWhiskerLeft H' αG.symm ≪≫
      (Functor.associator H' G (testInclusion Z.top)).symm)

/-- Any restriction of actual inverse image takes a pinned constant core
object to the pinned constant object on its source. -/
def corePullbackConstantIso (X Z : TestSpace) (p : Z.top ⟶ X.top)
    (H : TestCategory X.top ⥤ TestCategory Z.top)
    (αH : H ⋙ testInclusion Z.top ≅ testInclusion X.top ⋙ derivedPullback (R := ℝ) p)
    (v : TestCategory X.top) (w : TestCategory Z.top)
    (vi : v.obj ≅ realConstantComplex X.top) (wi : w.obj ≅ realConstantComplex Z.top) :
    H.obj v ≅ w :=
  (testInclusion Z.top).preimageIso
    (αH.app v ≪≫ (derivedPullback (R := ℝ) p).mapIso vi ≪≫
      derivedPullbackSingleIso p 0 (realConstant X.top) ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf Z.top) 0).mapIso
        (Submission.Obl.hs304_verdier_core_stability.constantPullbackIso p) ≪≫ wi.symm)

end
end Submission.Obl.hs304_compact_cylinder_neutral
