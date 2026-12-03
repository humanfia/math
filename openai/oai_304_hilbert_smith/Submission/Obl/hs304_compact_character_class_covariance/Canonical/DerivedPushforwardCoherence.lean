-- Adapted from LOT o004, session x0111, 3874ddf,
-- Submission/Obl/hs304_local_exclusion/DerivedPushforwardCoherence.lean. Only the owned module/namespace prefix was changed.
import Submission.Obl.hs304_compact_character_class_covariance.Canonical.DerivedCompositionCoherence
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Coherence for the actual direct-image comparison of module sheaves. -/

namespace Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (R : Type) [Ring R] {X Y Z W : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
  [HasDerivedCategory.{1} (CoeffSheaf R Z)] [HasDerivedCategory.{1} (CoeffSheaf R W)]

/-- Strict ordinary push composition identifies the accepted sheaf
comparison with the generic comparison normalized by its actual unit. -/
theorem derivedPushforwardCompIso_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : DerivedSheaves (R := R) X) :
    (derivedPushforwardCompIso R f g).hom.app K =
      (derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)).hom.app K := by
  simp only [derivedPushforwardCompIso, Iso.trans_hom, NatTrans.comp_app,
    derivedPlusNatIso, pushforwardCompIso, Iso.symm_hom, Iso.refl_inv]
  have hi := congr_app (NatTrans.rightDerivedFunctorPlus_id
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f ⋙
      TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)) K
  exact (congrArg (fun v => v ≫
    (derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
      (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)).hom.app K) hi).trans
        (Category.id_comp _)

theorem derivedPushforwardCompIso_inv (f : X ⟶ Y) (g : Y ⟶ Z)
    (K : DerivedSheaves (R := R) X) :
    (derivedPushforwardCompIso R f g).inv.app K =
      (derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)).inv.app K := by
  have h : (derivedPushforwardCompIso R f g).app K =
      (derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)).app K :=
    Iso.ext (derivedPushforwardCompIso_hom R f g K)
  exact congrArg (fun e => e.inv) h

/-- The actual direct-image comparison satisfies associativity on every
bounded-below derived sheaf object, over any ring. -/
theorem derivedPushforwardCompIso_hom_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (K : DerivedSheaves (R := R) X) :
    (derivedPushforwardCompIso R (f ≫ g) h).hom.app K ≫
        (derivedPushforward (R := R) h).map ((derivedPushforwardCompIso R f g).hom.app K) =
      (derivedPushforwardCompIso R f (g ≫ h)).hom.app K ≫
        (derivedPushforwardCompIso R g h).hom.app ((derivedPushforward (R := R) f).obj K) := by
  rw [derivedPushforwardCompIso_hom, derivedPushforwardCompIso_hom,
    derivedPushforwardCompIso_hom, derivedPushforwardCompIso_hom]
  exact derivedCompositionIso_hom_assoc_app
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h) K

/-- The same fixed associativity law in the inverse direction. -/
theorem derivedPushforwardCompIso_inv_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (K : DerivedSheaves (R := R) X) :
    (derivedPushforward (R := R) h).map ((derivedPushforwardCompIso R f g).inv.app K) ≫
        (derivedPushforwardCompIso R (f ≫ g) h).inv.app K =
      (derivedPushforwardCompIso R g h).inv.app ((derivedPushforward (R := R) f).obj K) ≫
        (derivedPushforwardCompIso R f (g ≫ h)).inv.app K := by
  rw [derivedPushforwardCompIso_inv, derivedPushforwardCompIso_inv,
    derivedPushforwardCompIso_inv, derivedPushforwardCompIso_inv]
  exact derivedCompositionIso_inv_assoc_app
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h) K

end
end Submission.Obl.hs304_compact_character_class_covariance.Canonical.Sheaves
