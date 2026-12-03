-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.DerivedSquareConjugation
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence

/-! Cochain unit formulas for actual direct-image composition and squares. -/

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

/-- The actual direct-image composition comparison factors the canonical
cochain units, for every bounded-below complex. -/
theorem derivedPushforwardCompIso_hom_fac_cochain
    (f : X ⟶ Y) (g : Y ⟶ Z) (L : CochainComplex.Plus (CoeffSheaf R X)) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) (f ≫ g)).rightDerivedFunctorPlusUnit.app L ≫
        (derivedPushforwardCompIso R f g).hom.app (DerivedCategory.Plus.Q.obj L) =
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlusUnit.app
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).mapCochainComplexPlus.obj L) ≫
        (derivedPushforward (R := R) g).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app L) := by
  dsimp only [derivedPushforwardCompIso, pushforwardCompIso, derivedPlusNatIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, NatTrans.comp_app]
  erw [NatTrans.rightDerivedFunctorPlus_id, NatTrans.id_app, Category.id_comp]
  exact Submission.Lib.HS304TestTopology.derivedCompositionIso_hom_fac_cochain
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g) L

omit [HasDerivedCategory (CoeffSheaf R Z)] in
/-- Equality transport of maps respects the actual canonical cochain unit. -/
theorem derivedPushforward_eqToIso_fac_cochain
    (f g : X ⟶ Y) (h : f = g) (L : CochainComplex.Plus (CoeffSheaf R X)) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app L ≫
        (eqToIso (congrArg (fun k : X ⟶ Y => derivedPushforward (R := R) k) h)).hom.app
          (DerivedCategory.Plus.Q.obj L) =
      DerivedCategory.Plus.Q.map
          ((eqToIso (congrArg (fun k : X ⟶ Y =>
            TopCat.Sheaf.pushforward (ModuleCat.{0} R) k) h)).hom.mapCochainComplexPlus.app L) ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).rightDerivedFunctorPlusUnit.app L := by
  subst g
  change _ ≫ 𝟙 _ = DerivedCategory.Plus.Q.map (𝟙 _) ≫ _
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)

omit [HasDerivedCategory (CoeffSheaf R Z)] in
/-- The ordinary direct-image composition square. -/
def pushforwardSquareIso :
    TopCat.Sheaf.pushforward (ModuleCat.{0} R) u ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ≅
      TopCat.Sheaf.pushforward (ModuleCat.{0} R) f' ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} R) v :=
  eqToIso (congrArg (fun k : X' ⟶ Y => TopCat.Sheaf.pushforward (ModuleCat.{0} R) k) h.symm)

omit [HasDerivedCategory (CoeffSheaf R Z)] in
/-- The actual derived direct-image square intertwines the composite
cochain units on its two sides. -/
theorem derivedPushforwardSquareIso_hom_fac_cochain
    (L : CochainComplex.Plus (CoeffSheaf R X')) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).rightDerivedFunctorPlusUnit.app
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) u).mapCochainComplexPlus.obj L) ≫
      (derivedPushforward (R := R) f).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) u).rightDerivedFunctorPlusUnit.app L) ≫
        (derivedPushforwardSquareIso R f f' u v h).hom.app (DerivedCategory.Plus.Q.obj L) =
    DerivedCategory.Plus.Q.map
        ((pushforwardSquareIso R f f' u v h).hom.mapCochainComplexPlus.app L) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) v).rightDerivedFunctorPlusUnit.app
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f').mapCochainComplexPlus.obj L) ≫
        (derivedPushforward (R := R) v).map
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) f').rightDerivedFunctorPlusUnit.app L) := by
  rw [← Category.assoc, ← derivedPushforwardCompIso_hom_fac_cochain R u f L]
  dsimp only [derivedPushforwardSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc,
    derivedPushforward_eqToIso_fac_cochain R (u ≫ f) (f' ≫ v) h.symm L]
  rw [Category.assoc, derivedPushforwardCompIso_hom_fac_cochain R f' v L]
  rfl

end

end Submission.Lib.HS304ProperSheaves
