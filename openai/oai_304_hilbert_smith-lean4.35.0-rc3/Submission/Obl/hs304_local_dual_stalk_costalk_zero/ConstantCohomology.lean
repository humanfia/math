-- Adapted from: here:o181, session x0659, commit e2ea532.
import Submission.Lib.HS304SheafWitt
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

set_option autoImplicit false

namespace Submission.Obl.hs304_local_dual_stalk_costalk_zero

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance cohomologyDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Shifting the constant by `-q` places it in actual cochain degree `q`. -/
def shiftedConstantSingleIso (X : TopCat.{0}) (q : ℤ) :
    (realConstantComplex X)⟦-q⟧ ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj (realConstant X) :=
  ((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso (-q) q 0
    (by omega)).app (realConstant X)

/-- The only cohomology sheaf of the shifted constant is the actual constant sheaf. -/
def constantShiftCohomologyIso (X : TopCat.{0}) (q : ℤ) :
    cohomologySheaf X ((realConstantComplex X)⟦-q⟧) q ≅ realConstant X :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).mapIso
      (shiftedConstantSingleIso X q) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) q).app
      (realConstant X)

/-- Vanishing away from that degree holds for every integer `q`. -/
theorem constantShiftCohomologyIsZero (X : TopCat.{0}) (q r : ℤ) (hr : r ≠ q) :
    IsZero (cohomologySheaf X ((realConstantComplex X)⟦-q⟧) r) := by
  let e := (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).mapIso
    (shiftedConstantSingleIso X q)
  apply IsZero.of_iso _ e
  rcases lt_or_gt_of_ne hr with h | h
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ q r h
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ q r h

end

end Submission.Obl.hs304_local_dual_stalk_costalk_zero
