-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 845f4372 (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedOpenBaseChangePasting.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedSquarePasting
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.OpenBaseChangePasting
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.PushUnitComposition
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedInvariantPush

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

local instance openPastingRestrictionAdditive (R : Type) [Ring R]
    {U X : TopCat.{0}} (i : U ⟶ X) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).Additive where
  map_add := by intros; rfl

local instance openPastingRestrictionInjective (R : Type) [Ring R]
    {U X : TopCat.{0}} (i : U ⟶ X) (hi : IsOpenEmbedding i) :
    (openModuleRestriction R i hi).PreservesInjectiveObjects :=
  openRestriction_preservesInjectiveObjects R i hi

/-- Equality with the actual abstract composition comparison, using the
already checked component identity. -/
theorem derivedPushforwardCompIso_eq (R : Type) [Ring R] {X Y Z : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R Z)] (f : X ⟶ Y) (h : Y ⟶ Z) :
    derivedPushforwardCompIso R f h =
      derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h) := by
  apply Iso.ext
  apply NatTrans.ext
  funext A
  exact derivedPushforwardCompIso_hom_app R f h A

/-- Horizontal pasting for the specific sectionwise open-base-change
comparison used by ambientOpenBaseChange, with the actual prescribed
direct-image composition isomorphisms. -/
theorem derivedPushforwardOpenSquareIso_pasting
    (R : Type) [Ring R] {X Y Z X' Y' Z' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R Z)] [HasDerivedCategory (CoeffSheaf R X')]
    [HasDerivedCategory (CoeffSheaf R Y')] [HasDerivedCategory (CoeffSheaf R Z')]
    (f : X ⟶ Y) (h : Y ⟶ Z) (f' : X' ⟶ Y') (h' : Y' ⟶ Z')
    (i : X' ⟶ X) (k : Y' ⟶ Y) (l : Z' ⟶ Z)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (s₁ : IsPullback i f' f k) (s₂ : IsPullback k h' h l)
    (s₃ : IsPullback i (f' ≫ h') (f ≫ h) l) :
    derivedPushforwardOpenSquareIso R (f ≫ h) (f' ≫ h') i l hi hl s₃ =
      Functor.isoWhiskerRight (derivedPushforwardCompIso R f h)
          (openModuleRestriction R l hl).rightDerivedFunctorPlus ≪≫
        Functor.isoWhiskerLeft (derivedPushforward (R := R) f)
          (derivedPushforwardOpenSquareIso R h h' k l hk hl s₂) ≪≫
        Functor.isoWhiskerRight (derivedPushforwardOpenSquareIso R f f' i k hi hk s₁)
          (derivedPushforward (R := R) h') ≪≫
        Functor.isoWhiskerLeft (openModuleRestriction R i hi).rightDerivedFunctorPlus
          (derivedPushforwardCompIso R f' h').symm := by
  have z := deriveSquareIso_pasting
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f')
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h')
    (openModuleRestriction R i hi) (openModuleRestriction R k hk)
    (openModuleRestriction R l hl)
    (pushforwardOpenSquareIso R f f' i k hi hk s₁)
    (pushforwardOpenSquareIso R h h' k l hk hl s₂)
  rw [← pushforwardOpenSquareIso_pasting R f h f' h' i k l hi hk hl s₁ s₂ s₃] at z
  rw [derivedPushforwardCompIso_eq, derivedPushforwardCompIso_eq]
  exact z

/-- Equality transport in the horizontal maps is respected by the fixed
open-square comparison. Proofs of the cartesian property contribute no map. -/
theorem derivedPushforwardOpenSquareIso_eqToIso
    (R : Type) [Ring R] {X Y U V : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R U)] [HasDerivedCategory (CoeffSheaf R V)]
    (f₀ f₁ : X ⟶ Y) (g₀ g₁ : U ⟶ V) (hf : f₀ = f₁) (hg : g₀ = g₁)
    (i : U ⟶ X) (k : V ⟶ Y) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (s₀ : IsPullback i g₀ f₀ k) (s₁ : IsPullback i g₁ f₁ k) :
    Functor.isoWhiskerRight
        (eqToIso (congrArg (fun f => derivedPushforward (R := R) f) hf))
        (openModuleRestriction R k hk).rightDerivedFunctorPlus ≪≫
        derivedPushforwardOpenSquareIso R f₁ g₁ i k hi hk s₁ =
      derivedPushforwardOpenSquareIso R f₀ g₀ i k hi hk s₀ ≪≫
        Functor.isoWhiskerLeft (openModuleRestriction R i hi).rightDerivedFunctorPlus
          (eqToIso (congrArg (fun g => derivedPushforward (R := R) g) hg)) := by
  subst f₁
  subst g₁
  simp only [eqToIso_refl, Functor.isoWhiskerLeft_refl, Functor.isoWhiskerRight_refl,
    Iso.refl_trans, Iso.trans_refl]

/-- The fixed open-base-change map intertwines an invariant source action
with its actual restriction to the open source. This is an equality of
the canonical maps at every derived object. -/
theorem derivedInvariantPushEnd_openBaseChange
    (R : Type) [Ring R] {X Y U V : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R U)] [HasDerivedCategory (CoeffSheaf R V)]
    (q : X ⟶ Y) (p : U ⟶ V) (g : X ⟶ X) (h : U ⟶ U)
    (hq : g ≫ q = q) (hp : h ≫ p = p)
    (i : U ⟶ X) (k : V ⟶ Y) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback i p q k) (sg : IsPullback i h g i)
    {A : DerivedSheaves (R := R) X}
    (a : A ⟶ (derivedPushforward (R := R) g).obj A) :
    (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
        (derivedInvariantPushEnd R q g hq a) ≫
        (derivedPushforwardOpenSquareIso R q p i k hi hk sq).hom.app A =
      (derivedPushforwardOpenSquareIso R q p i k hi hk sq).hom.app A ≫
        derivedInvariantPushEnd R p h hp
          ((openModuleRestriction R i hi).rightDerivedFunctorPlus.map a ≫
            (derivedPushforwardOpenSquareIso R g h i i hi hi sg).hom.app A) := by
  have sq₃ : IsPullback i (h ≫ p) (g ≫ q) k := by
    simpa only [hq, hp] using sq
  have he := congrArg (fun e => e.hom.app A)
    (derivedPushforwardOpenSquareIso_eqToIso R (g ≫ q) q (h ≫ p) p hq hp
      i k hi hk sq₃ sq)
  have hd := congrArg (fun e => e.hom.app A)
    (derivedPushforwardOpenSquareIso_pasting R g q h p i i k hi hi hk sg sq sq₃)
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app] at he hd
  have hc :
      (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
          ((derivedPushforwardCompIso R g q).inv.app A) ≫
        (openModuleRestriction R k hk).rightDerivedFunctorPlus.map
          ((derivedPushforwardCompIso R g q).hom.app A) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  dsimp only [derivedInvariantPushEnd, derivedPushforward, Functor.comp_obj,
    Functor.comp_map] at *
  simp only [Functor.map_comp, Category.assoc]
  erw [he, hd]
  simp only [Category.assoc]
  erw [reassoc_of% hc]
  erw [reassoc_of% (derivedPushforwardOpenSquareIso R q p i k hi hk sq).hom.naturality a]

/-- A source-change morphism is transported by the same fixed open squares.
This applies to a collapse map as well as to an invariant self-map, and
does not require the source morphism or its derived unit to be invertible. -/
theorem derivedSourceMap_openBaseChange
    (R : Type) [Ring R] {X Y Z X' Y' Z' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R Z)] [HasDerivedCategory (CoeffSheaf R X')]
    [HasDerivedCategory (CoeffSheaf R Y')] [HasDerivedCategory (CoeffSheaf R Z')]
    (f : X ⟶ Y) (q : Y ⟶ Z) (f' : X' ⟶ Y') (p : Y' ⟶ Z')
    (i : X' ⟶ X) (k : Y' ⟶ Y) (l : Z' ⟶ Z)
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hl : IsOpenEmbedding l)
    (s₁ : IsPullback i f' f k) (s₂ : IsPullback k p q l)
    (s₃ : IsPullback i (f' ≫ p) (f ≫ q) l)
    {A : DerivedSheaves (R := R) Y} {B : DerivedSheaves (R := R) X}
    (a : A ⟶ (derivedPushforward (R := R) f).obj B) :
    (openModuleRestriction R l hl).rightDerivedFunctorPlus.map
        ((derivedPushforward (R := R) q).map a ≫
          (derivedPushforwardCompIso R f q).inv.app B) ≫
        (derivedPushforwardOpenSquareIso R (f ≫ q) (f' ≫ p) i l hi hl s₃).hom.app B =
      (derivedPushforwardOpenSquareIso R q p k l hk hl s₂).hom.app A ≫
        (derivedPushforward (R := R) p).map
          ((openModuleRestriction R k hk).rightDerivedFunctorPlus.map a ≫
            (derivedPushforwardOpenSquareIso R f f' i k hi hk s₁).hom.app B) ≫
        (derivedPushforwardCompIso R f' p).inv.app
          ((openModuleRestriction R i hi).rightDerivedFunctorPlus.obj B) := by
  have hd := congrArg (fun e => e.hom.app B)
    (derivedPushforwardOpenSquareIso_pasting R f q f' p i k l hi hk hl s₁ s₂ s₃)
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app] at hd
  have hc :
      (openModuleRestriction R l hl).rightDerivedFunctorPlus.map
          ((derivedPushforwardCompIso R f q).inv.app B) ≫
        (openModuleRestriction R l hl).rightDerivedFunctorPlus.map
          ((derivedPushforwardCompIso R f q).hom.app B) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact CategoryTheory.Functor.map_id _ _
  dsimp only [derivedPushforward, Functor.comp_obj, Functor.comp_map] at *
  simp only [Functor.map_comp, Category.assoc]
  erw [hd]
  erw [reassoc_of% hc]
  erw [reassoc_of% (derivedPushforwardOpenSquareIso R q p k l hk hl s₂).hom.naturality a]

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
