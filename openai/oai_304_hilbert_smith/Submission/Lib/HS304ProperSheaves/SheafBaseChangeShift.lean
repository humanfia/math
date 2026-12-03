-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.DerivedAdjunctionShift
import Submission.Lib.HS304ProperSheaves.AdjunctionComparisonShift
import Submission.Lib.HS304DerivedSheaves.DerivedBaseChange

/-! The canonical sheaf adjunctions and base-change mate commute with shifts. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type) [Ring R] {X Y Z : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)]
    [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    [HasDerivedCategory.{1} (CoeffSheaf R Z)]

/-- The actual inverse-image/direct-image adjunction uses compatible shifts. -/
theorem derivedPullbackPushforwardAdjunction_commShift (f : X ⟶ Y) :
    (derivedPullbackPushforwardAdjunction (R := R) f).CommShift ℤ := by
  exact exactDerivedAdjunction_commShift
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f)

/-- The actual direct-image composition comparison respects chosen shifts. -/
theorem derivedPushforwardCompIso_commShift (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (derivedPushforwardCompIso R f g).hom ℤ := by
  have := derivedPlusNatIso_commShift (pushforwardCompIso R f g).symm
  have := derivedCompositionIso_commShift
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)
  dsimp only [derivedPushforwardCompIso, Iso.trans_hom]
  infer_instance

/-- The actual inverse-image composition comparison respects chosen shifts. -/
theorem derivedPullbackCompIso_commShift (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.CommShift (derivedPullbackCompIso R f g).hom ℤ := by
  have := derivedPullbackPushforwardAdjunction_commShift R (f ≫ g)
  have := derivedPullbackPushforwardAdjunction_commShift R f
  have := derivedPullbackPushforwardAdjunction_commShift R g
  have := derivedPushforwardCompIso_commShift R f g
  have := adjunctionOfNatIsoRight_commShift (A := ℤ)
    (derivedPullbackPushforwardAdjunction (R := R) (f ≫ g))
    (derivedPushforwardCompIso R f g)
  exact leftAdjointUniq_commShift _ _

variable {X' Y' : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X')]
    [HasDerivedCategory.{1} (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)

/-- The actual inverse-image square comparison commutes with shifts. -/
theorem derivedPullbackSquareIso_commShift :
    NatTrans.CommShift (derivedPullbackSquareIso R f f' u v h).hom ℤ := by
  have h₁ := derivedPullbackCompIso_commShift R f' v
  have h₂ := derivedPullbackCompIso_commShift R u f
  have h₁' : NatTrans.CommShift (derivedPullbackCompIso R f' v).inv ℤ :=
    NatTrans.CommShift.of_iso_inv _ _
  have heq' (a b : X' ⟶ Y) (hab : a = b) : NatTrans.CommShift
      (eqToIso (congrArg (fun k : X' ⟶ Y => derivedPullback (R := R) k) hab)).hom ℤ := by
    subst b
    change NatTrans.CommShift (𝟙 (derivedPullback (R := R) a)) ℤ
    infer_instance
  have heq := heq' (f' ≫ v) (u ≫ f) h
  dsimp only [derivedPullbackSquareIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- Pulling the actual direct-image counit around a square respects shifts. -/
theorem derivedBaseChangeCounit_commShift :
    NatTrans.CommShift (derivedBaseChangeCounit R f f' u v h) ℤ := by
  have := derivedPullbackSquareIso_commShift R f f' u v h
  have := derivedPullbackPushforwardAdjunction_commShift R f
  dsimp only [derivedBaseChangeCounit]
  infer_instance

/-- The canonical derived base-change mate is compatible with chosen shifts.
Invertibility is a separate geometric assertion. -/
theorem derivedBaseChange_commShift :
    NatTrans.CommShift (derivedBaseChange R f f' u v h) ℤ := by
  have := derivedBaseChangeCounit_commShift R f f' u v h
  have := derivedPullbackPushforwardAdjunction_commShift R f'
  dsimp only [derivedBaseChange]
  infer_instance

end

end Submission.Lib.HS304ProperSheaves
