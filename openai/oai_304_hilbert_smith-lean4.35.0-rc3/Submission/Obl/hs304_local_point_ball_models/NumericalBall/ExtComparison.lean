-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/ExtComparison.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.BasicDegrees

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance extComparisonDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The actual ordinary direct image of the fixed point constant sheaf. -/
abbrev pointSheaf (X : TopCat.{0}) (z : X) : RealSheaf X :=
  (TopCat.Sheaf.pushforward (ModuleCat ℝ)
    (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
      (realConstant TestSpace.point.top)

/-- The literal derived costalk Hom in a nonnegative degree is the Ext group
from the actual ordinary point direct image. -/
def pointCostalkExtEquiv (X : TopCat.{0}) [T2Space X] [HasExt (RealSheaf X)]
    (z : X) (k : ℕ) :
    ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦(k : ℤ)⟧) ≃
      Abelian.Ext (pointSheaf X z) (realConstant X) k := by
  let e₀ := pointPushSingleIso X z
  let e₁ := (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app (pointSheaf X z)
  let e₂ := (DerivedCategory.Plus.ι.commShiftIso (k : ℤ)).app (realConstantComplex X) ≪≫
    (shiftFunctor _ (k : ℤ)).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app (realConstant X))
  exact e₀.homFromEquiv.trans
    ((Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).homEquiv.trans
      ((Iso.homCongr e₁ e₂).trans Abelian.Ext.homEquiv.symm))

/-- Vanishing can be checked on the actual Ext group without changing its source sheaf. -/
theorem point_costalk_subsingleton_iff_ext (X : TopCat.{0}) [T2Space X]
    [HasExt (RealSheaf X)] (z : X) (k : ℕ) :
    Subsingleton ((derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦(k : ℤ)⟧) ↔
      Subsingleton (Abelian.Ext (pointSheaf X z) (realConstant X) k) := by
  let e := pointCostalkExtEquiv X z k
  constructor
  · intro h
    exact @Function.Injective.subsingleton _ _ _ e.symm.injective h
  · intro h
    exact @Function.Injective.subsingleton _ _ _ e.injective h

end
end Submission.Obl.hs304_local_point_ball_models.NumericalBall
