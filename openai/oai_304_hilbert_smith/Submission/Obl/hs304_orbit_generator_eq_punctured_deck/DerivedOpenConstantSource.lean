-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 33e13427 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedOpenConstantSource.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedOpenConstantActions
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedIdentityUnits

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

local instance openConstantSourceRestrictionAdditive (R : Type) [Ring R]
    {U X : TopCat.{0}} (i : U ⟶ X) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

theorem functor_sourceDiagram {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) {U V W L : D} {A B : E}
    (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ L) (d : U ⟶ L)
    (s : A ⟶ B) (t : B ⟶ F.obj W) (q : A ⟶ F.obj U)
    (h : s ≫ t = q ≫ F.map a ≫ F.map b) (hd : a ≫ b ≫ c = d) :
    s ≫ t ≫ F.map c = q ≫ F.map d := by
  calc
    s ≫ t ≫ F.map c = (q ≫ F.map a ≫ F.map b) ≫ F.map c := by
      rw [← Category.assoc, h]
    _ = q ≫ F.map (a ≫ b ≫ c) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = q ≫ F.map d := congrArg (fun z => q ≫ F.map z) hd

/-- When the source map restricts to the identity, its canonical
coefficient-one source change disappears under the actual open squares. -/
theorem canonicalConstantSourceMap_openBaseChange
    (R : Type) [Ring R] (A : ModuleCat.{0} R) {X Y Z U V : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]
    [HasDerivedCategory.{1} (CoeffSheaf R Z)] [HasDerivedCategory.{1} (CoeffSheaf R U)]
    [HasDerivedCategory.{1} (CoeffSheaf R V)]
    (f : X ⟶ Y) (q : Y ⟶ Z) (p : U ⟶ V)
    (i : U ⟶ X) (k : U ⟶ Y) (l : V ⟶ Z)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (sf : IsPullback i (𝟙 U) f k) (sq : IsPullback k p q l)
    (s : IsPullback i p (f ≫ q) l) :
    let B := (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
      (constantModuleSheaf R A X)
    (openModuleRestriction R l hl).rightDerivedFunctorPlus.map
        ((derivedPushforward (R := R) q).map (canonicalConstantDerivedPush R A f) ≫
          (derivedPushforwardCompIso R f q).inv.app B) ≫
        (derivedPushforwardOpenSquareIso R (f ≫ q) p i l hi hl s).hom.app B ≫
        (derivedPushforward (R := R) p).map (squareConstantRestrictionIso R A i hi).hom =
      (derivedPushforwardOpenSquareIso R q p k l hk hl sq).hom.app _ ≫
        (derivedPushforward (R := R) p).map (squareConstantRestrictionIso R A k hk).hom := by
  let B := (DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
    (constantModuleSheaf R A X)
  let εi := squareConstantRestrictionIso R A i hi
  let εk := squareConstantRestrictionIso R A k hk
  let a := (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
      (canonicalConstantDerivedPush R A f) ≫
    (derivedPushforwardOpenSquareIso R f (𝟙 U) i k hi hk sf).hom.app B
  have hn := (derivedPushforwardIdIso R).hom.naturality εi.hom
  change (derivedPushforward (R := R) (𝟙 U)).map εi.hom ≫
      (derivedPushforwardIdIso R).hom.app _ =
    (derivedPushforwardIdIso R).hom.app _ ≫ εi.hom at hn
  have hc : a ≫ (derivedPushforward (R := R) (𝟙 U)).map εi.hom =
      εk.hom ≫ canonicalConstantDerivedPush R A (𝟙 U) := by
    simpa only [a, B, εi, εk, Category.assoc] using
      canonicalConstantDerivedPush_openSquare R A f (𝟙 U) i k hi hk sf
  have ha : a ≫ (derivedPushforwardIdIso R).hom.app _ ≫ εi.hom = εk.hom := by
    calc
      a ≫ (derivedPushforwardIdIso R).hom.app _ ≫ εi.hom =
          (a ≫ (derivedPushforward (R := R) (𝟙 U)).map εi.hom) ≫
            (derivedPushforwardIdIso R).hom.app _ := by
        simpa only [Category.assoc] using congrArg (fun z => a ≫ z) hn.symm
      _ = (εk.hom ≫ canonicalConstantDerivedPush R A (𝟙 U)) ≫
          (derivedPushforwardIdIso R).hom.app _ := congrArg (fun z => z ≫ _) hc
      _ = εk.hom := by
        rw [Category.assoc, canonicalConstantDerivedPush_id, Category.comp_id]
  have hd := derivedSourceMap_openBaseChange R f q (𝟙 U) p i k l hi hk hl
    sf sq (by simpa only [Category.id_comp] using s)
    (canonicalConstantDerivedPush R A f)
  have hcomp := derivedPushforwardCompIso_id_left_inv R p
    ((openModuleRestriction R i hi).rightDerivedFunctorPlus.obj B)
  have hd' := hd.trans (congrArg (fun z =>
    (derivedPushforwardOpenSquareIso R q p k l hk hl sq).hom.app _ ≫
      (derivedPushforward (R := R) p).map a ≫ z) hcomp)
  exact functor_sourceDiagram (derivedPushforward (R := R) p)
    a ((derivedPushforwardIdIso R).hom.app _) εi.hom εk.hom
    ((openModuleRestriction R l hl).rightDerivedFunctorPlus.map
      ((derivedPushforward (R := R) q).map (canonicalConstantDerivedPush R A f) ≫
        (derivedPushforwardCompIso R f q).inv.app B))
    ((derivedPushforwardOpenSquareIso R (f ≫ q) p i l hi hl s).hom.app B)
    ((derivedPushforwardOpenSquareIso R q p k l hk hl sq).hom.app _)
    hd' ha

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
