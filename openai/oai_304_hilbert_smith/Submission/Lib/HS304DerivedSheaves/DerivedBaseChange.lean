-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! The canonical derived base-change map as the mate of inverse-image composition.
No base-change isomorphism theorem is assumed. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Functor

variable (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
  [HasDerivedCategory.{1} (CoeffSheaf R X')] [HasDerivedCategory.{1} (CoeffSheaf R Y')]
  (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
  (h : f' ≫ v = u ≫ f)

/-- Inverse images agree around a commutative square. -/
noncomputable def derivedPullbackSquareIso :
    derivedPullback (R := R) v ⋙ derivedPullback (R := R) f' ≅
      derivedPullback (R := R) f ⋙ derivedPullback (R := R) u :=
  (derivedPullbackCompIso R f' v).symm ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y => derivedPullback (R := R) k) h) ≪≫
    derivedPullbackCompIso R u f

/-- Pulling back the direct-image counit around the square. -/
noncomputable def derivedBaseChangeCounit :
    (derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v) ⋙
      derivedPullback (R := R) f' ⟶ derivedPullback (R := R) u :=
  (Functor.associator _ _ _).hom ≫
    whiskerLeft (derivedPushforward (R := R) f) (derivedPullbackSquareIso R f f' u v h).hom ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (derivedPullbackPushforwardAdjunction (R := R) f).counit
      (derivedPullback (R := R) u) ≫
    (derivedPullback (R := R) u).leftUnitor.hom

/-- The canonical map v* Rf* -> Rf'* u*. Its construction is formal;
proper or open base change requires a separate proof that it is invertible. -/
noncomputable def derivedBaseChange :
    derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v ⟶
      derivedPullback (R := R) u ⋙ derivedPushforward (R := R) f' :=
  (derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v).rightUnitor.inv ≫
    whiskerLeft (derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v)
      (derivedPullbackPushforwardAdjunction (R := R) f').unit ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (derivedBaseChangeCounit R f f' u v h) (derivedPushforward (R := R) f')

/-- The component is the ordinary adjunction mate of the pulled-back counit. -/
theorem derivedBaseChange_app (A : DerivedSheaves (R := R) X) :
    (derivedBaseChange R f f' u v h).app A =
      (derivedPullbackPushforwardAdjunction (R := R) f').unit.app
          ((derivedPullback (R := R) v).obj ((derivedPushforward (R := R) f).obj A)) ≫
        (derivedPushforward (R := R) f').map ((derivedBaseChangeCounit R f f' u v h).app A) := by
  simp only [derivedBaseChange, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp,
    Functor.whiskerRight_app]
  rfl

end Submission.Lib.HS304DerivedSheaves
