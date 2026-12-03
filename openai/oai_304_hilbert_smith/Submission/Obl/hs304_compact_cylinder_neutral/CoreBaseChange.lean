import Submission.Obl.hs304_compact_cylinder_neutral.ProperBaseChange
import Submission.Lib.HS304SheafWitt

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coreBaseChangeDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- An actual ambient base-change comparison restricts to the full cores,
with any specified underlying comparisons for the core functors. -/
def corePullbackPushforwardIso (W Y W' Y' : TestSpace)
    (f : W.top ⟶ Y.top) (f' : W'.top ⟶ Y'.top)
    (u : W'.top ⟶ W.top) (v : Y'.top ⟶ Y.top)
    (F : TestCategory W.top ⥤ TestCategory Y.top)
    (G : TestCategory W'.top ⥤ TestCategory Y'.top)
    (H : TestCategory Y.top ⥤ TestCategory Y'.top)
    (H' : TestCategory W.top ⥤ TestCategory W'.top)
    (αF : F ⋙ testInclusion Y.top ≅ testInclusion W.top ⋙ derivedPush f)
    (αG : G ⋙ testInclusion Y'.top ≅ testInclusion W'.top ⋙ derivedPush f')
    (αH : H ⋙ testInclusion Y'.top ≅
      testInclusion Y.top ⋙ derivedPullback (R := ℝ) v)
    (αH' : H' ⋙ testInclusion W'.top ≅
      testInclusion W.top ⋙ derivedPullback (R := ℝ) u)
    (bc : derivedPush f ⋙ derivedPullback (R := ℝ) v ≅
      derivedPullback (R := ℝ) u ⋙ derivedPush f') :
    F ⋙ H ≅ H' ⋙ G :=
  ((Functor.FullyFaithful.ofFullyFaithful (testInclusion Y'.top)).whiskeringRight
      (TestCategory W.top)).preimageIso
    (Functor.associator F H (testInclusion Y'.top) ≪≫
      Functor.isoWhiskerLeft F αH ≪≫
      (Functor.associator F (testInclusion Y.top) (derivedPullback (R := ℝ) v)).symm ≪≫
      Functor.isoWhiskerRight αF (derivedPullback (R := ℝ) v) ≪≫
      Functor.associator (testInclusion W.top) (derivedPush f) (derivedPullback (R := ℝ) v) ≪≫
      Functor.isoWhiskerLeft (testInclusion W.top) bc ≪≫
      (Functor.associator (testInclusion W.top) (derivedPullback (R := ℝ) u) (derivedPush f')).symm ≪≫
      Functor.isoWhiskerRight αH'.symm (derivedPush f') ≪≫
      Functor.associator H' (testInclusion W'.top) (derivedPush f') ≪≫
      Functor.isoWhiskerLeft H' αG.symm ≪≫
      (Functor.associator H' G (testInclusion Y'.top)).symm)

end
end Submission.Obl.hs304_compact_cylinder_neutral
