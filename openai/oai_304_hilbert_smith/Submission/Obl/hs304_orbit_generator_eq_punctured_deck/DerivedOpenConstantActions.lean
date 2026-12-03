-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 0ef9b093 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedOpenConstantActions.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenBaseChangePasting
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenSquareConstants

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance openConstantActionRestrictionAdditive (R : Type) [Ring R]
    {U X : TopCat.{0}} (i : U ⟶ X) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

theorem derivedInvariantPushEnd_intertwine_source
    (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    (q : X ⟶ Y) (g : X ⟶ X) (hq : g ≫ q = q)
    {A B : DerivedSheaves (R := R) X} (e : A ⟶ B)
    (a : A ⟶ (derivedPushforward (R := R) g).obj A)
    (b : B ⟶ (derivedPushforward (R := R) g).obj B)
    (he : a ≫ (derivedPushforward (R := R) g).map e = e ≫ b) :
    derivedInvariantPushEnd R q g hq a ≫ (derivedPushforward (R := R) q).map e =
      (derivedPushforward (R := R) q).map e ≫ derivedInvariantPushEnd R q g hq b := by
  simp only [derivedInvariantPushEnd, Category.assoc]
  rw [← (eqToIso (congrArg (fun f => derivedPushforward (R := R) f) hq)).hom.naturality e]
  erw [← reassoc_of% ((derivedPushforwardCompIso R g q).inv.naturality e)]
  rw [← Category.assoc, ← Functor.map_comp, he, Functor.map_comp]
  simp only [Category.assoc]

/-- The canonical coefficient-one invariant action commutes with the
literal open-square and coefficient restriction comparisons. -/
theorem canonicalConstantInvariantPushEnd_openBaseChange
    (R : Type) [Ring R] (A : ModuleCat.{0} R) {X Y U V : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    [HasDerivedCategory.{1} (CoeffSheaf R U)] [HasDerivedCategory.{1} (CoeffSheaf R V)]
    (q : X ⟶ Y) (p : U ⟶ V) (g : X ⟶ X) (h : U ⟶ U)
    (hq : g ≫ q = q) (hp : h ≫ p = p)
    (i : U ⟶ X) (k : V ⟶ Y) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback i p q k) (sg : IsPullback i h g i) :
    let B := (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
      (constantModuleSheaf R A X)
    let e := (derivedPushforwardOpenSquareIso R q p i k hi hk sq).hom.app B ≫
      (derivedPushforward (R := R) p).map (squareConstantRestrictionIso R A i hi).hom
    (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
        (derivedInvariantPushEnd R q g hq (canonicalConstantDerivedPush R A g)) ≫ e =
      e ≫ derivedInvariantPushEnd R p h hp (canonicalConstantDerivedPush R A h) := by
  dsimp only
  rw [← Category.assoc,
    derivedInvariantPushEnd_openBaseChange R q p g h hq hp i k hi hk sq sg]
  rw [Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun z => (derivedPushforwardOpenSquareIso R q p i k hi hk sq).hom.app _ ≫ z)
    (derivedInvariantPushEnd_intertwine_source R p h hp
      (squareConstantRestrictionIso R A i hi).hom
      ((openModuleRestriction R i hi).rightDerivedFunctorPlus.map
          (canonicalConstantDerivedPush R A g) ≫
        (derivedPushforwardOpenSquareIso R g h i i hi hi sg).hom.app _)
      (canonicalConstantDerivedPush R A h)
      (by
        simpa only [Category.assoc] using
          canonicalConstantDerivedPush_openSquare R A g h i i hi hi sg))


end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
