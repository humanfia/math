-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1137, commit 921bc511 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedInvariantComposition.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedCompositionCoherence
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedInvariantPush

/-! Canonical invariant-source endomorphisms commute with further direct image. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (R : Type) [Ring R] {X Y Z V : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R Z)] [HasDerivedCategory (CoeffSheaf R V)]

/-- Inverse composition comparisons satisfy the same associativity square. -/
theorem derivedPushforwardCompIso_inv_assoc_app
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V)
    (A : DerivedSheaves (R := R) X) :
    (derivedPushforward (R := R) h).map ((derivedPushforwardCompIso R f g).inv.app A) ≫
        (derivedPushforwardCompIso R (f ≫ g) h).inv.app A =
      (derivedPushforwardCompIso R g h).inv.app
          ((derivedPushforward (R := R) f).obj A) ≫
        (derivedPushforwardCompIso R f (g ≫ h)).inv.app A := by
  have he :
      (derivedPushforwardCompIso R (f ≫ g) h).app A ≪≫
          (derivedPushforward (R := R) h).mapIso
            ((derivedPushforwardCompIso R f g).app A) =
        (derivedPushforwardCompIso R f (g ≫ h)).app A ≪≫
          (derivedPushforwardCompIso R g h).app
            ((derivedPushforward (R := R) f).obj A) := by
    apply Iso.ext
    exact derivedPushforwardCompIso_assoc_app R f g h A
  simpa only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv] using
    congrArg Iso.inv he

omit [HasDerivedCategory (CoeffSheaf R V)] in
/-- Equality transport in the first map is compatible with the actual
canonical composition comparison. -/
theorem derivedPushforwardCompIso_eqToIso_first
    (f f' : X ⟶ Y) (hf : f = f') (g : Y ⟶ Z)
    (A : DerivedSheaves (R := R) X) :
    (derivedPushforward (R := R) g).map
        ((eqToIso (congrArg (fun k : X ⟶ Y => derivedPushforward (R := R) k) hf)).hom.app A) ≫
        (derivedPushforwardCompIso R f' g).inv.app A =
      (derivedPushforwardCompIso R f g).inv.app A ≫
        (eqToIso (congrArg (fun k : X ⟶ Y =>
          derivedPushforward (R := R) (k ≫ g)) hf)).hom.app A := by
  subst f'
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  erw [(derivedPushforward (R := R) g).map_id, Category.id_comp]

omit [HasDerivedCategory (CoeffSheaf R V)] in
set_option maxHeartbeats 1000000 in
/-- Pushing an invariant upstairs action to a further target gives the
same literal endomorphism as pushing directly to the composite target. -/
theorem derivedInvariantPushEnd_postcomp
    (q : X ⟶ Y) (g : X ⟶ X) (hq : g ≫ q = q) (t : Y ⟶ Z)
    {A : DerivedSheaves (R := R) X}
    (a : A ⟶ (derivedPushforward (R := R) g).obj A) :
    (derivedPushforward (R := R) t).map (derivedInvariantPushEnd R q g hq a) ≫
        (derivedPushforwardCompIso R q t).inv.app A =
      (derivedPushforwardCompIso R q t).inv.app A ≫
        derivedInvariantPushEnd R (q ≫ t) g
          (by simpa only [Category.assoc] using congrArg (fun k : X ⟶ Y => k ≫ t) hq) a := by
  dsimp only [derivedInvariantPushEnd]
  simp only [Functor.map_comp, Category.assoc]
  rw [derivedPushforwardCompIso_eqToIso_first R (g ≫ q) q hq t A]
  rw [← Category.assoc ((derivedPushforward (R := R) t).map
    ((derivedPushforwardCompIso R g q).inv.app A))]
  rw [derivedPushforwardCompIso_inv_assoc_app R g q t A]
  simp only [Category.assoc]
  erw [reassoc_of% ((derivedPushforwardCompIso R q t).inv.naturality a)]

omit [HasDerivedCategory (CoeffSheaf R V)] in
set_option maxHeartbeats 1000000 in
/-- An intertwining through any source presentation remains an intertwining
through the canonical comparison to a further target. -/
theorem derivedInvariantPushEnd_intertwine_postcomp
    (q : X ⟶ Y) (g : X ⟶ X) (hq : g ≫ q = q) (t : Y ⟶ Z)
    {A : DerivedSheaves (R := R) X}
    (a : A ⟶ (derivedPushforward (R := R) g).obj A)
    {B : DerivedSheaves (R := R) Y} (e : B ⟶ (derivedPushforward (R := R) q).obj A)
    (v : End B) (he : v ≫ e = e ≫ derivedInvariantPushEnd R q g hq a) :
    (derivedPushforward (R := R) t).map v ≫
        ((derivedPushforward (R := R) t).map e ≫
          (derivedPushforwardCompIso R q t).inv.app A) =
      ((derivedPushforward (R := R) t).map e ≫
        (derivedPushforwardCompIso R q t).inv.app A) ≫
          derivedInvariantPushEnd R (q ≫ t) g
            (by simpa only [Category.assoc] using congrArg (fun k : X ⟶ Y => k ≫ t) hq) a := by
  rw [← (derivedPushforward (R := R) t).map_comp_assoc, he,
    Functor.map_comp, Category.assoc, derivedInvariantPushEnd_postcomp R q g hq t a]
  simp only [Category.assoc]

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
