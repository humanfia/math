-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.AdjunctionConjugateComparison
import Submission.Lib.HS304DerivedSheaves.DerivedBaseChange

/-! The canonical inverse-image square conjugates to the direct-image square. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (R : Type) [Ring R] {X Y Z : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R Z)]

/-- The actual inverse-image composition comparison is conjugate to the
chosen direct-image composition comparison, with its original adjunctions. -/
theorem derivedPullbackCompIso_inv_conjugate (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (derivedPullbackPushforwardAdjunction (R := R) (f ≫ g))
      ((derivedPullbackPushforwardAdjunction (R := R) g).comp
        (derivedPullbackPushforwardAdjunction (R := R) f))
      (derivedPullbackCompIso R f g).inv = (derivedPushforwardCompIso R f g).hom :=
  leftAdjointUniq_ofNatIsoRight_inv_conjugate
    (derivedPullbackPushforwardAdjunction (R := R) (f ≫ g))
    ((derivedPullbackPushforwardAdjunction (R := R) g).comp
      (derivedPullbackPushforwardAdjunction (R := R) f))
    (derivedPushforwardCompIso R f g)

/-- The same conjugation equation for the forward inverse-image comparison. -/
theorem derivedPullbackCompIso_hom_conjugate (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv
      ((derivedPullbackPushforwardAdjunction (R := R) g).comp
        (derivedPullbackPushforwardAdjunction (R := R) f))
      (derivedPullbackPushforwardAdjunction (R := R) (f ≫ g))
      (derivedPullbackCompIso R f g).hom = (derivedPushforwardCompIso R f g).inv :=
  leftAdjointUniq_ofNatIsoRight_hom_conjugate
    (derivedPullbackPushforwardAdjunction (R := R) (f ≫ g))
    ((derivedPullbackPushforwardAdjunction (R := R) g).comp
      (derivedPullbackPushforwardAdjunction (R := R) f))
    (derivedPushforwardCompIso R f g)

omit [HasDerivedCategory (CoeffSheaf R Z)] in
/-- Equality of maps transports the actual adjunction on both sides. -/
theorem derivedPullback_eqToIso_conjugate (f g : X ⟶ Y) (h : f = g) :
    conjugateEquiv (derivedPullbackPushforwardAdjunction (R := R) g)
      (derivedPullbackPushforwardAdjunction (R := R) f)
      (eqToIso (congrArg (fun k : X ⟶ Y => derivedPullback (R := R) k) h)).hom =
      (eqToIso (congrArg (fun k : X ⟶ Y => derivedPushforward (R := R) k) h.symm)).hom := by
  subst g
  simpa only [eqToIso_refl, Iso.refl_hom] using
    conjugateEquiv_id (derivedPullbackPushforwardAdjunction (R := R) f)

variable {X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)

omit [HasDerivedCategory (CoeffSheaf R Z)] in
/-- The actual direct-image square uses the canonical chosen composition maps. -/
def derivedPushforwardSquareIso :
    derivedPushforward (R := R) u ⋙ derivedPushforward (R := R) f ≅
      derivedPushforward (R := R) f' ⋙ derivedPushforward (R := R) v :=
  (derivedPushforwardCompIso R u f).symm ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y => derivedPushforward (R := R) k) h.symm) ≪≫
      derivedPushforwardCompIso R f' v

omit [HasDerivedCategory (CoeffSheaf R Z)] in
/-- The inverse-image square is the conjugate of the direct-image square. -/
theorem derivedPullbackSquareIso_conjugate :
    conjugateEquiv
      ((derivedPullbackPushforwardAdjunction (R := R) f).comp
        (derivedPullbackPushforwardAdjunction (R := R) u))
      ((derivedPullbackPushforwardAdjunction (R := R) v).comp
        (derivedPullbackPushforwardAdjunction (R := R) f'))
      (derivedPullbackSquareIso R f f' u v h).hom =
      (derivedPushforwardSquareIso R f f' u v h).hom := by
  dsimp only [derivedPullbackSquareIso, derivedPushforwardSquareIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [conjugateEquiv_comp_three]
  rw [derivedPullbackCompIso_hom_conjugate R u f,
    derivedPullback_eqToIso_conjugate R (f' ≫ v) (u ≫ f) h,
    derivedPullbackCompIso_inv_conjugate R f' v]

end

end Submission.Lib.HS304ProperSheaves
