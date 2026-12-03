-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedBaseChange
import Mathlib.CategoryTheory.Adjunction.Mates

/-! Mate equations for the actual canonical derived base-change map. -/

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

/-- The pulled-back counit of an arbitrary square of left adjoints. -/
def squareCounit (adj : L ⊣ P) (α : TwoSquare V L L' U) :
    (P ⋙ V) ⋙ L' ⟶ U :=
  (Functor.associator _ _ _).hom ≫
    whiskerLeft P α.natTrans ≫ (Functor.associator _ _ _).inv ≫
      whiskerRight adj.counit U ≫ U.leftUnitor.hom

/-- The unit/counit construction used by the accepted base-change map. -/
def squareMate (adj : L ⊣ P) (adj' : L' ⊣ P')
    (α : TwoSquare V L L' U) : P ⋙ V ⟶ U ⋙ P' :=
  (P ⋙ V).rightUnitor.inv ≫ whiskerLeft (P ⋙ V) adj'.unit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight (squareCounit adj α) P'

/-- The mates correspondence in the single-counit component form. -/
theorem mateEquiv_app_counit_form (adj : L ⊣ P) (adj' : L' ⊣ P')
    (α : TwoSquare V L L' U) (A : D) :
    (mateEquiv adj adj' α).natTrans.app A =
      adj'.unit.app (V.obj (P.obj A)) ≫
        P'.map (α.natTrans.app (P.obj A) ≫ U.map (adj.counit.app A)) := by
  simp only [mateEquiv, Equiv.coe_fn_mk, TwoSquare.mk, TwoSquare.natTrans,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_obj, Functor.comp_map, Functor.map_comp,
    Category.id_comp]
  erw [Category.comp_id]

/-- The counit equation with explicit natural-transformation components. -/
theorem mateEquiv_counit_natTrans (adj : L ⊣ P) (adj' : L' ⊣ P')
    (α : TwoSquare V L L' U) (A : D) :
    L'.map ((mateEquiv adj adj' α).natTrans.app A) ≫
        adj'.counit.app (U.obj A) =
      α.natTrans.app (P.obj A) ≫ U.map (adj.counit.app A) :=
  mateEquiv_counit adj adj' α A

/-- The unit equation with explicit natural-transformation components. -/
theorem mateEquiv_unit_natTrans (adj : L ⊣ P) (adj' : L' ⊣ P')
    (α : TwoSquare V L L' U) (B : C) :
    V.map (adj.unit.app B) ≫ (mateEquiv adj adj' α).natTrans.app (L.obj B) =
      adj'.unit.app (V.obj B) ≫ P'.map (α.natTrans.app B) :=
  unit_mateEquiv adj adj' α B

/-- The unit/counit construction is exactly the mates correspondence. -/
theorem squareMate_eq_mateEquiv (adj : L ⊣ P) (adj' : L' ⊣ P')
    (α : TwoSquare V L L' U) :
    squareMate adj adj' α = (mateEquiv adj adj' α).natTrans := by
  apply NatTrans.ext
  funext A
  rw [mateEquiv_app_counit_form]
  simp only [squareMate, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Category.id_comp]
  apply congrArg (fun t => adj'.unit.app (V.obj (P.obj A)) ≫ P'.map t)
  simp only [squareCounit, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Category.id_comp]
  dsimp only [Functor.comp_obj]
  erw [Category.comp_id]

end Abstract

variable (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)

/-- The inverse-image comparison as a square in the mates correspondence. -/
def derivedInverseImageSquare :
    TwoSquare (derivedPullback (R := R) v) (derivedPullback (R := R) f)
      (derivedPullback (R := R) f') (derivedPullback (R := R) u) :=
  TwoSquare.mk _ _ _ _ (derivedPullbackSquareIso R f f' u v h).hom

/-- The accepted canonical base-change map is precisely the usual mate. -/
theorem derivedBaseChange_eq_mate :
    derivedBaseChange R f f' u v h =
      (mateEquiv (derivedPullbackPushforwardAdjunction (R := R) f)
        (derivedPullbackPushforwardAdjunction (R := R) f')
          (derivedInverseImageSquare R f f' u v h)).natTrans := by
  exact squareMate_eq_mateEquiv
    (derivedPullbackPushforwardAdjunction (R := R) f)
    (derivedPullbackPushforwardAdjunction (R := R) f')
    (derivedInverseImageSquare R f f' u v h)

/-- The actual base-change map obeys the defining counit square. -/
theorem derivedBaseChange_counit (A : DerivedSheaves (R := R) X) :
    (derivedPullback (R := R) f').map ((derivedBaseChange R f f' u v h).app A) ≫
        (derivedPullbackPushforwardAdjunction (R := R) f').counit.app
          ((derivedPullback (R := R) u).obj A) =
      (derivedPullbackSquareIso R f f' u v h).hom.app
          ((derivedPushforward (R := R) f).obj A) ≫
        (derivedPullback (R := R) u).map
          ((derivedPullbackPushforwardAdjunction (R := R) f).counit.app A) := by
  have hc := congr_app (derivedBaseChange_eq_mate R f f' u v h) A
  exact (congrArg (fun t => (derivedPullback (R := R) f').map t ≫
    (derivedPullbackPushforwardAdjunction (R := R) f').counit.app
      ((derivedPullback (R := R) u).obj A)) hc).trans
    (mateEquiv_counit_natTrans (derivedPullbackPushforwardAdjunction (R := R) f)
      (derivedPullbackPushforwardAdjunction (R := R) f')
      (derivedInverseImageSquare R f f' u v h) A)

/-- The actual base-change map obeys the defining unit square. -/
theorem derivedBaseChange_unit (B : DerivedSheaves (R := R) Y) :
    (derivedPullback (R := R) v).map
        ((derivedPullbackPushforwardAdjunction (R := R) f).unit.app B) ≫
      (derivedBaseChange R f f' u v h).app ((derivedPullback (R := R) f).obj B) =
    (derivedPullbackPushforwardAdjunction (R := R) f').unit.app
        ((derivedPullback (R := R) v).obj B) ≫
      (derivedPushforward (R := R) f').map
        ((derivedPullbackSquareIso R f f' u v h).hom.app B) := by
  have hc := congr_app (derivedBaseChange_eq_mate R f f' u v h)
    ((derivedPullback (R := R) f).obj B)
  exact (congrArg (fun t => (derivedPullback (R := R) v).map
    ((derivedPullbackPushforwardAdjunction (R := R) f).unit.app B) ≫ t) hc).trans
    (mateEquiv_unit_natTrans (derivedPullbackPushforwardAdjunction (R := R) f)
      (derivedPullbackPushforwardAdjunction (R := R) f')
      (derivedInverseImageSquare R f f' u v h) B)

/-- A component of base change is uniquely determined by its counit square. -/
theorem derivedBaseChange_app_eq_of_counit
    (A : DerivedSheaves (R := R) X)
    (b : (derivedPullback (R := R) v).obj ((derivedPushforward (R := R) f).obj A) ⟶
      (derivedPushforward (R := R) f').obj ((derivedPullback (R := R) u).obj A))
    (hb : (derivedPullback (R := R) f').map b ≫
        (derivedPullbackPushforwardAdjunction (R := R) f').counit.app
          ((derivedPullback (R := R) u).obj A) =
      (derivedPullbackSquareIso R f f' u v h).hom.app
          ((derivedPushforward (R := R) f).obj A) ≫
        (derivedPullback (R := R) u).map
          ((derivedPullbackPushforwardAdjunction (R := R) f).counit.app A)) :
    b = (derivedBaseChange R f f' u v h).app A := by
  apply ((derivedPullbackPushforwardAdjunction (R := R) f').homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit]
  exact hb.trans (derivedBaseChange_counit R f f' u v h A).symm

/-- A natural comparison is the canonical map if it has the canonical
counit compatibility. -/
theorem derivedBaseChange_eq_of_counit
    (β : derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v ⟶
      derivedPullback (R := R) u ⋙ derivedPushforward (R := R) f')
    (hβ : ∀ A : DerivedSheaves (R := R) X,
      (derivedPullback (R := R) f').map (β.app A) ≫
        (derivedPullbackPushforwardAdjunction (R := R) f').counit.app
          ((derivedPullback (R := R) u).obj A) =
      (derivedPullbackSquareIso R f f' u v h).hom.app
          ((derivedPushforward (R := R) f).obj A) ≫
        (derivedPullback (R := R) u).map
          ((derivedPullbackPushforwardAdjunction (R := R) f).counit.app A)) :
    β = derivedBaseChange R f f' u v h := by
  apply NatTrans.ext
  funext A
  exact derivedBaseChange_app_eq_of_counit R f f' u v h A (β.app A) (hβ A)

end

end Submission.Lib.HS304ProperSheaves
