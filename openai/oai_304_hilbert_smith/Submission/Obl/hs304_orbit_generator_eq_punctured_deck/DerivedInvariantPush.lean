-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0994, commit c5e3f10b (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedInvariantPush.lean.
-- Only the namespace was renamed into this obligation's namespace; the copied
-- CanonicalCoefficientNaturality was replaced by its accepted lib module (x1212).
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.InvariantPush
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.PushUnitComposition
import Submission.Lib.HS304DerivedSheaves.SheafComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304OpenCoefficientTransport
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]

/-- Canonical equality transport intertwines the fixed degree-zero units. -/
theorem canonicalDegreeZeroPushUnit_eqToIso (q q' : X ⟶ Y) (h : q = q')
    (A : CoeffSheaf R X) :
    (DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).map
        ((eqToIso (congrArg (fun f : X ⟶ Y =>
          TopCat.Sheaf.pushforward (ModuleCat.{0} R) f) h)).hom.app A) ≫
      canonicalDegreeZeroPushUnit R q' A =
    canonicalDegreeZeroPushUnit R q A ≫
      (eqToIso (congrArg (fun f : X ⟶ Y => derivedPushforward (R := R) f) h)).hom.app
        ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj A) := by
  subst q'
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  erw [(DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).map_id,
    Category.id_comp, Category.comp_id]

/-- The actual derived endomorphism associated to an invariant upstairs map. -/
def derivedInvariantPushEnd (q : X ⟶ Y) (g : X ⟶ X) (h : g ≫ q = q)
    {A : DerivedSheaves (R := R) X}
    (a : A ⟶ (derivedPushforward (R := R) g).obj A) :
    End ((derivedPushforward (R := R) q).obj A) :=
  (derivedPushforward (R := R) q).map a ≫
    (derivedPushforwardCompIso R g q).inv.app A ≫
      (eqToIso (congrArg (fun f : X ⟶ Y => derivedPushforward (R := R) f) h)).hom.app A

/-- The fixed degree-zero unit carries invariant ordinary direct-image maps
to their actual derived maps through the prescribed composition comparison. -/
theorem canonicalDegreeZeroPushUnit_invariant
    (q : X ⟶ Y) (g : X ⟶ X) (h : g ≫ q = q) (A : CoeffSheaf R X)
    (a : A ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj A)
:
    (DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).map
        (invariantPushEnd R q g h a) ≫ canonicalDegreeZeroPushUnit R q A =
      canonicalDegreeZeroPushUnit R q A ≫
        derivedInvariantPushEnd R q g h
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).map a ≫
            canonicalDegreeZeroPushUnit R g A) := by
  have hcomp := canonicalDegreeZeroPushUnit_comp R g q A
  let Q := derivedPushforward (R := R) q
  have heq := canonicalDegreeZeroPushUnit_eqToIso R (g ≫ q) q h A
  have hc : canonicalDegreeZeroPushUnit R (g ≫ q) A =
      canonicalDegreeZeroPushUnit R q
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} R) g).obj A) ≫
        Q.map (canonicalDegreeZeroPushUnit R g A) ≫
          (derivedPushforwardCompIso R g q).inv.app
            ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj A) := by
    rw [← Category.assoc, ← hcomp, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id (canonicalDegreeZeroPushUnit R (g ≫ q) A)).symm
  dsimp only [Q] at hc
  dsimp only [invariantPushEnd, derivedInvariantPushEnd]
  rw [Functor.map_comp, Category.assoc, heq, hc]
  simp only [Category.assoc]
  erw [reassoc_of% (canonicalDegreeZeroPushUnit_naturality R q a).symm]
  simp only [Functor.map_comp, Category.assoc]

/-- Coefficient-one inverse images use the same invariant derived map, with
the exact degree-zero unit and the actual composition comparison. -/
theorem canonicalConstantDerivedPush_invariant
    (q : X ⟶ Y) (g : X ⟶ X) (h : g ≫ q = q) (B : ModuleCat.{0} R) :
    (DerivedCategory.Plus.singleFunctor (CoeffSheaf R Y) 0).map
        (invariantPushEnd R q g h (constantModulePush R B g)) ≫
      canonicalDegreeZeroPushUnit R q (constantModuleSheaf R B X) =
    canonicalDegreeZeroPushUnit R q (constantModuleSheaf R B X) ≫
      derivedInvariantPushEnd R q g h (canonicalConstantDerivedPush R B g) :=
  canonicalDegreeZeroPushUnit_invariant R q g h (constantModuleSheaf R B X)
    (constantModulePush R B g)

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
