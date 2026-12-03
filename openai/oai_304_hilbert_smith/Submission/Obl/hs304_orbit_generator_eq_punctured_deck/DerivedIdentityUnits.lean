-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1000, commit 1115ca3c (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedIdentityUnits.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedSingleSquare
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.PushUnitComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

theorem derivedCompositionIso_id_left {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] :
    (derivedCompositionIso (𝟭 C) F).hom ≫
        Functor.whiskerRight (derivedIdentityIso C).hom F.rightDerivedFunctorPlus =
      𝟙 F.rightDerivedFunctorPlus := by
  apply Functor.rightDerived_ext F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatTrans.id_app]
  erw [reassoc_of% (derivedCompositionIso_hom_fac_cochain (𝟭 C) F K)]
  rw [← F.rightDerivedFunctorPlus.map_comp, derivedIdentityIso_hom_fac]
  change F.rightDerivedFunctorPlusUnit.app K ≫
      F.rightDerivedFunctorPlus.map (𝟙 (DerivedCategory.Plus.Q.obj K)) =
    F.rightDerivedFunctorPlusUnit.app K ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem derivedCompositionIso_id_left_inv {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (A : DerivedCategory.Plus C) :
    (derivedCompositionIso (𝟭 C) F).inv.app A =
      F.rightDerivedFunctorPlus.map ((derivedIdentityIso C).hom.app A) := by
  apply (cancel_epi ((derivedCompositionIso (𝟭 C) F).hom.app A)).1
  rw [Iso.hom_inv_id_app]
  exact (congrArg (fun τ => τ.app A) (derivedCompositionIso_id_left F)).symm

theorem squareSingleComparison_id_inv {C : Type*} [Category* C] [Abelian C]
    (n : ℤ) (A : C) : (squareSingleComparison (𝟭 C) n A).inv = 𝟙 _ := by
  apply (CochainComplex.Plus.ι C).map_injective
  simp only [squareSingleComparison, Functor.preimageIso_inv, Functor.map_preimage,
    CategoryTheory.Functor.map_id]
  change (HomologicalComplex.singleMapHomologicalComplex (𝟭 C)
    (ComplexShape.up ℤ) n).inv.app A = _
  rw [HomologicalComplex.singleMapHomologicalComplex_id_inv_app]
  rfl

theorem squareSingleUnit_id {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [EnoughInjectives C] (n : ℤ) (A : C) :
    squareSingleUnit (𝟭 C) n A ≫
        (derivedIdentityIso C).hom.app ((DerivedCategory.Plus.singleFunctor C n).obj A) =
      𝟙 _ := by
  simp only [squareSingleUnit, squareSingleComparison_id_inv,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  exact derivedIdentityIso_hom_fac ((squareSinglePlus C n).obj A)

theorem derivedPushforwardIdIso_hom_app (R : Type) [Ring R] {X : TopCat.{0}}
    [HasDerivedCategory.{1} (CoeffSheaf R X)] (A : DerivedSheaves (R := R) X) :
    (derivedPushforwardIdIso R).hom.app A =
      (derivedIdentityIso (CoeffSheaf R X)).hom.app A := by
  have he : (derivedPlusNatIso (pushforwardIdIso R X)).hom =
      𝟙 (𝟭 (CoeffSheaf R X)).rightDerivedFunctorPlus := by
    change NatTrans.rightDerivedFunctorPlus (𝟙 (𝟭 (CoeffSheaf R X))) = 𝟙 _
    exact NatTrans.rightDerivedFunctorPlus_id _
  change (derivedPlusNatIso (pushforwardIdIso R X)).hom.app A ≫ _ = _
  rw [he, NatTrans.id_app]
  erw [Category.id_comp]

theorem canonicalConstantDerivedPush_id (R : Type) [Ring R] (A : ModuleCat.{0} R)
    (X : TopCat.{0}) [HasDerivedCategory.{1} (CoeffSheaf R X)] :
    canonicalConstantDerivedPush R A (𝟙 X) ≫
        (derivedPushforwardIdIso R).hom.app
          ((DerivedCategory.Plus.singleFunctor (CoeffSheaf R X) 0).obj
            (constantModuleSheaf R A X)) = 𝟙 _ := by
  rw [derivedPushforwardIdIso_hom_app]
  simp only [canonicalConstantDerivedPush, constantModulePush_id,
    CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  rw [← squareSingleUnit_push]
  exact squareSingleUnit_id 0 (constantModuleSheaf R A X)

theorem derivedPushforwardCompIso_id_left_inv (R : Type) [Ring R]
    {X Y : TopCat.{0}} [HasDerivedCategory.{1} (CoeffSheaf R X)]
    [HasDerivedCategory.{1} (CoeffSheaf R Y)] (p : X ⟶ Y)
    (A : DerivedSheaves (R := R) X) :
    (derivedPushforwardCompIso R (𝟙 X) p).inv.app A =
      (derivedPushforward (R := R) p).map ((derivedPushforwardIdIso R).hom.app A) := by
  apply (cancel_epi ((derivedPushforwardCompIso R (𝟙 X) p).hom.app A)).1
  rw [Iso.hom_inv_id_app, derivedPushforwardCompIso_hom_app,
    derivedPushforwardIdIso_hom_app]
  exact (congrArg (fun τ => τ.app A)
    (derivedCompositionIso_id_left (TopCat.Sheaf.pushforward (ModuleCat.{0} R) p))).symm

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
