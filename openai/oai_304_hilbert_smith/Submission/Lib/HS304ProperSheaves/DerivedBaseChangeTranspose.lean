-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.DerivedBaseChangeMate
import Submission.Lib.HS304ProperSheaves.DerivedSquareConjugation

/-! The second, inclusion-unit description of canonical derived base change. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Abstract

variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    {V : C ⥤ E} {U : D ⥤ H} {L : C ⥤ D} {P : D ⥤ C}
    {L' : E ⥤ H} {P' : H ⥤ E}

/-- The inverse mates correspondence in the single-unit component form. -/
theorem mateEquiv_symm_app_unit_form (adj : L ⊣ P) (adj' : L' ⊣ P')
    (β : TwoSquare P U V P') (B : C) :
    ((mateEquiv adj adj').symm β).natTrans.app B =
      L'.map (V.map (adj.unit.app B) ≫ β.natTrans.app (L.obj B)) ≫
        adj'.counit.app (U.obj (L.obj B)) := by
  simp only [mateEquiv, Equiv.coe_fn_symm_mk, TwoSquare.mk, TwoSquare.natTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.id_comp]
  erw [Category.comp_id]
  erw [L'.map_id, Category.id_comp, L'.map_id, Category.id_comp]
  exact (Category.assoc _ _ _).symm

/-- A square is computed by the inverse-mate formula as soon as its
transpose is identified. -/
theorem mateEquiv_app_of_transpose (adj : L ⊣ P) (adj' : L' ⊣ P')
    (α : TwoSquare V L L' U) (β : TwoSquare P U V P')
    (h : (mateEquiv adj adj' α).natTrans = β.natTrans) (B : C) :
    α.natTrans.app B =
      L'.map (V.map (adj.unit.app B) ≫ β.natTrans.app (L.obj B)) ≫
        adj'.counit.app (U.obj (L.obj B)) := by
  have he : mateEquiv adj adj' α = β := h
  have hh := congrArg (fun t => ((mateEquiv adj adj').symm t).natTrans.app B) he
  simp only [Equiv.symm_apply_apply] at hh
  exact hh.trans (mateEquiv_symm_app_unit_form adj adj' β B)

end Abstract

variable (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)

/-- Transposing the accepted canonical base-change map in the other
direction gives the actual direct-image composition square. -/
theorem derivedBaseChange_transpose :
    (mateEquiv (derivedPullbackPushforwardAdjunction (R := R) u)
      (derivedPullbackPushforwardAdjunction (R := R) v)
      (TwoSquare.mk _ _ _ _ (derivedBaseChange R f f' u v h))).natTrans =
      (derivedPushforwardSquareIso R f f' u v h).hom := by
  have he := congrArg
    (fun t : derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v ⟶
        derivedPullback (R := R) u ⋙ derivedPushforward (R := R) f' =>
      (mateEquiv (derivedPullbackPushforwardAdjunction (R := R) u)
        (derivedPullbackPushforwardAdjunction (R := R) v)
        (TwoSquare.mk _ _ _ _ t)).natTrans)
    (derivedBaseChange_eq_mate R f f' u v h)
  have hi := iterated_mateEquiv_conjugateEquiv
    (derivedPullbackPushforwardAdjunction (R := R) f)
    (derivedPullbackPushforwardAdjunction (R := R) f')
    (derivedPullbackPushforwardAdjunction (R := R) v)
    (derivedPullbackPushforwardAdjunction (R := R) u)
    (derivedInverseImageSquare R f f' u v h)
  exact he.trans (hi.trans (derivedPullbackSquareIso_conjugate R f f' u v h))

/-- Canonical derived base change can equivalently be computed from the
inclusion unit and the direct-image square, followed by the target counit. -/
theorem derivedBaseChange_app_unit_form (A : DerivedSheaves (R := R) X) :
    (derivedBaseChange R f f' u v h).app A =
      (derivedPullback (R := R) v).map
        ((derivedPushforward (R := R) f).map
            ((derivedPullbackPushforwardAdjunction (R := R) u).unit.app A) ≫
          (derivedPushforwardSquareIso R f f' u v h).hom.app
            ((derivedPullback (R := R) u).obj A)) ≫
        (derivedPullbackPushforwardAdjunction (R := R) v).counit.app
          ((derivedPushforward (R := R) f').obj ((derivedPullback (R := R) u).obj A)) :=
  mateEquiv_app_of_transpose (derivedPullbackPushforwardAdjunction (R := R) u)
    (derivedPullbackPushforwardAdjunction (R := R) v)
    (TwoSquare.mk _ _ _ _ (derivedBaseChange R f f' u v h))
    (TwoSquare.mk _ _ _ _ (derivedPushforwardSquareIso R f f' u v h).hom)
    (derivedBaseChange_transpose R f f' u v h) A

end

end Submission.Lib.HS304ProperSheaves
