-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/ConstantPullback.lean. Original source credits are retained below.
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance constantPullbackDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- Actual inverse image preserves the real constant sheaf, by uniqueness of left adjoints. -/
def realConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℝ) f).obj (realConstant Y) ≅ realConstant X := by
  let Γ (Z : TopCat.{0}) : RealSheaf Z ⥤ ModuleCat.{0} ℝ :=
    (sheafSections (Opens.grothendieckTopology Z) (ModuleCat.{0} ℝ)).obj (op ⊤)
  let a := (constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
    isTerminalTop).comp (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℝ) f)
  let e : TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f ⋙ Γ Y ≅ Γ X := Iso.refl _
  exact ((a.ofNatIsoRight e).leftAdjointUniq
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
      isTerminalTop)).app (ModuleCat.of ℝ ℝ)

/-- The actual derived inverse image preserves the pinned real constant complex. -/
def derivedRealConstantPullbackIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := ℝ) f).obj
      (realConstantComplex Y) ≅ realConstantComplex X :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (realConstant Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso (realConstantPullbackIso f)

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
