import Submission.Lib.HS304PuncturedDeck
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedInvariantPush

/-!
Object-level forms of the equality transports in `derivedInvariantPushEnd`
and `HS304PuncturedDeck.Data.regionEnd`.

Both definitions end with `(eqToIso h).hom.app A` for a functor equality `h`.
When two such terms differ only by unfolding (for instance `derivedPush` against
`derivedPushforward`, or two names of the same derived-category instance), the
kernel reduces the projection `NatTrans.app` by whnf of `eqToHom h`, which
tries to reduce the underlying `Eq.rec` and compares the two (propositionally
equal, not definitionally equal) functors. That check does not finish. The
forms below replace the transport by an `eqToHom` between objects, which the
kernel compares argument by argument.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance eqToHomNormalFormsDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z

/-- A component of an equality transport of functors is the object-level transport. -/
theorem eqToIso_hom_app_eqToHom {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (h : F = G) (A : C) : (eqToIso h).hom.app A = eqToHom (Functor.congr_obj h A) :=
  (congrArg (fun x => NatTrans.app x A) (eqToIso.hom h)).trans (eqToHom_app h A)

/-- `derivedInvariantPushEnd` with its final transport taken between objects. -/
theorem derivedInvariantPushEnd_eqToHom (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    (q : X ⟶ Y) (g : X ⟶ X) (hq : g ≫ q = q)
    {A : DerivedSheaves (R := R) X} (a : A ⟶ (derivedPushforward (R := R) g).obj A) :
    derivedInvariantPushEnd R q g hq a =
      (derivedPushforward (R := R) q).map a ≫ (derivedPushforwardCompIso R g q).inv.app A ≫
        eqToHom (Functor.congr_obj
          (congrArg (fun f : X ⟶ Y => derivedPushforward (R := R) f) hq) A) := by
  unfold derivedInvariantPushEnd
  rw [eqToIso_hom_app_eqToHom]

/-- The frozen `Data.regionEnd` with its final transport taken between objects. -/
theorem regionEnd_eqToHom {j : ℕ} (D : Data j) :
    D.regionEnd =
      (derivedPush (TopCat.ofHom D.projection)).map
          (canonicalConstantDerivedPush ℝ realComplexPlaneModule
            (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))) ≫
        (derivedPushforwardCompIso ℝ
          (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
          (TopCat.ofHom D.projection)).inv.app (Chart.coefficient D.region.top) ≫
        eqToHom (Functor.congr_obj (congrArg (fun f => derivedPush f) D.translation_over)
          (Chart.coefficient D.region.top)) := by
  unfold Data.regionEnd
  rw [eqToIso_hom_app_eqToHom]

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
