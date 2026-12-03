-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.CanonicalConstants
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304CoefficientSheaf.DerivedExact
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
The canonical constant-coefficient map in the actual derived category.
The explicit single-complex comparisons follow the construction of session
x0254 on this LOT obligation, Submission/Lib/HS304SheafWitt/Canonical.lean.
No auxiliary isomorphism is substituted for the derived-functor unit.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

def degreeZeroPlusObject (R : Type) [Ring R] (X : TopCat.{0})
    (A : X.Sheaf (ModuleCat.{0} R)) : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} R)) :=
  ⟨(CochainComplex.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).obj A, ⟨0, inferInstance⟩⟩

def degreeZeroComparison (R : Type) [Ring R] (X : TopCat.{0})
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))] (A : X.Sheaf (ModuleCat.{0} R)) :
    DerivedCategory.Plus.Q.obj (degreeZeroPlusObject R X A) ≅
      (DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).obj A :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QCompιIso (X.Sheaf (ModuleCat.{0} R))).app (degreeZeroPlusObject R X A) ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso (X.Sheaf (ModuleCat.{0} R)) 0).app A).symm)

def degreeZeroPushComparison (R : Type) [Ring R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (A : X.Sheaf (ModuleCat.{0} R)) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).mapCochainComplexPlus.obj
        (degreeZeroPlusObject R X A) ≅
      degreeZeroPlusObject R Y ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) :=
  (CochainComplex.Plus.ι (Y.Sheaf (ModuleCat.{0} R))).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) (ComplexShape.up ℤ) 0).app A)

/-- The actual derived-functor unit on a sheaf placed in degree zero. -/
def canonicalDegreeZeroPushUnit (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    (f : X ⟶ Y) (A : X.Sheaf (ModuleCat.{0} R)) :
    (DerivedCategory.Plus.singleFunctor (Y.Sheaf (ModuleCat.{0} R)) 0).obj
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).obj A) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).obj A) :=
  (degreeZeroComparison R Y _).inv ≫
    DerivedCategory.Plus.Q.map (degreeZeroPushComparison R f A).inv ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app
        (degreeZeroPlusObject R X A) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus.map
        (degreeZeroComparison R X A).hom

theorem canonicalDegreeZeroPushUnit_isIso_of_iso (R : Type) [Ring R]
    {X Y : TopCat.{0}} [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))]
    (e : X ≅ Y) (A : X.Sheaf (ModuleCat.{0} R)) :
    IsIso (canonicalDegreeZeroPushUnit R e.hom A) := by
  letI := moduleSheafPushforward_exact_of_iso R e
  haveI : IsIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) e.hom).rightDerivedFunctorPlusUnit.app
      (degreeZeroPlusObject R X A)) :=
    Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact _ _
  dsimp only [canonicalDegreeZeroPushUnit]
  infer_instance

/-- The canonical constant map, followed by the actual derived unit. -/
def canonicalConstantDerivedPush (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))] (f : X ⟶ Y) :
    (DerivedCategory.Plus.singleFunctor (Y.Sheaf (ModuleCat.{0} R)) 0).obj
        (constantModuleSheaf R A Y) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).obj
          (constantModuleSheaf R A X)) :=
  (DerivedCategory.Plus.singleFunctor (Y.Sheaf (ModuleCat.{0} R)) 0).map
      (constantModulePush R A f) ≫
    canonicalDegreeZeroPushUnit R f (constantModuleSheaf R A X)

/-- The canonical degree-zero constant map of a homeomorphism is invertible. -/
theorem canonicalConstantDerivedPush_isIso_of_iso (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))] (e : X ≅ Y) :
    IsIso (canonicalConstantDerivedPush R A e.hom) := by
  haveI := constantModulePush_isIso_of_iso R A e
  haveI := canonicalDegreeZeroPushUnit_isIso_of_iso R e (constantModuleSheaf R A X)
  dsimp only [canonicalConstantDerivedPush]
  infer_instance

end

end Submission.Lib.HS304TestTopology
