import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants
import Submission.Lib.HS304CoefficientSheaf.OrbitDirectImage
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory
open Submission.Lib.HS304TestTopology Submission.Lib.HS304CoefficientSheaf
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Exact direct image makes its actual degree-zero derived unit invertible. -/
theorem canonicalDegreeZeroPushUnit_isIso_of_exact (R : Type) [Ring R]
    {X Y : TopCat.{0}} [HasDerivedCategory.{1} (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory.{1} (Y.Sheaf (ModuleCat.{0} R))]
    (f : X ⟶ Y) [(TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).PreservesHomology]
    (A : X.Sheaf (ModuleCat.{0} R)) :
    IsIso (canonicalDegreeZeroPushUnit.{1, 1} R f A) := by
  haveI : IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app
      (degreeZeroPlusObject R X A)) :=
    Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact _ _
  dsimp only [canonicalDegreeZeroPushUnit]
  infer_instance

/-- The literal compact profinite orbit unit used in the canonical
character model is invertible for every coefficient sheaf. -/
theorem compactOrbit_degreeZeroPushUnit_isIso (R G X : Type) [Ring R] [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [AddAction G X] [ContinuousVAdd G X]
    [HasDerivedCategory.{1} ((TopCat.of X).Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory.{1} ((TopCat.of (Quotient (AddAction.orbitRel G X))).Sheaf
      (ModuleCat.{0} R))]
    (A : (TopCat.of X).Sheaf (ModuleCat.{0} R)) :
    IsIso (canonicalDegreeZeroPushUnit.{1, 1} R (addOrbitProjection G X) A) := by
  letI := addOrbit_pushforward_exact R G X
  exact canonicalDegreeZeroPushUnit_isIso_of_exact R (addOrbitProjection G X) A

end
end Submission.Obl.hs304_concrete_character_measures
