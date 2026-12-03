-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x1137, commit 0b2feb3d (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedCompositionCoherence.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence
import Submission.Lib.HS304ProperSheaves.DerivedPushforwardFactors

/-! Coherence of the fixed derived composition comparisons. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

section Abstract

variable {C D E K : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Abelian C] [Abelian D] [Abelian E] [Abelian K]
    [HasDerivedCategory C] [HasDerivedCategory D]
    [HasDerivedCategory E] [HasDerivedCategory K]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ K)
    [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]

/-- Both ways of composing the actual derived comparisons give the same
map, as follows from their canonical cochain units. -/
theorem derivedCompositionIso_assoc :
    (derivedCompositionIso (F ⋙ G) H).hom ≫
        whiskerRight (derivedCompositionIso F G).hom H.rightDerivedFunctorPlus ≫
        (Functor.associator F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
          H.rightDerivedFunctorPlus).hom =
      (derivedCompositionIso F (G ⋙ H)).hom ≫
        whiskerLeft F.rightDerivedFunctorPlus (derivedCompositionIso G H).hom := by
  apply Functor.rightDerived_ext ((F ⋙ G ⋙ H).rightDerivedFunctorPlus)
    (F ⋙ G ⋙ H).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext L
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id]
  erw [reassoc_of% (derivedCompositionIso_hom_fac_cochain (F ⋙ G) H L)]
  rw [← H.rightDerivedFunctorPlus.map_comp,
    derivedCompositionIso_hom_fac_cochain F G L]
  rw [reassoc_of% (derivedCompositionIso_hom_fac_cochain F (G ⋙ H) L)]
  erw [(derivedCompositionIso G H).hom.naturality
    (F.rightDerivedFunctorPlusUnit.app L)]
  erw [reassoc_of% (derivedCompositionIso_hom_fac_cochain G H
    (F.mapCochainComplexPlus.obj L))]
  simp only [Functor.map_comp, Functor.comp_map]
  rfl

end Abstract

section Sheaves

variable (R : Type) [Ring R] {X Y Z V : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R Z)] [HasDerivedCategory (CoeffSheaf R V)]

/-- Ordinary direct-image composition is literal composition, so its
canonical derived comparison has the abstract canonical component. -/
private theorem pushforwardCompIso_hom_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    (derivedPushforwardCompIso R f g).hom =
      (derivedCompositionIso (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
        (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)).hom := by
  dsimp only [derivedPushforwardCompIso, pushforwardCompIso, derivedPlusNatIso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_inv]
  erw [NatTrans.rightDerivedFunctorPlus_id, Category.id_comp]

/-- Associativity for the prescribed sheaf direct-image comparisons. -/
theorem derivedPushforwardCompIso_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V) :
    (derivedPushforwardCompIso R (f ≫ g) h).hom ≫
        whiskerRight (derivedPushforwardCompIso R f g).hom
          (derivedPushforward (R := R) h) ≫
        (Functor.associator (derivedPushforward (R := R) f)
          (derivedPushforward (R := R) g) (derivedPushforward (R := R) h)).hom =
      (derivedPushforwardCompIso R f (g ≫ h)).hom ≫
        whiskerLeft (derivedPushforward (R := R) f)
          (derivedPushforwardCompIso R g h).hom := by
  rw [pushforwardCompIso_hom_eq, pushforwardCompIso_hom_eq,
    pushforwardCompIso_hom_eq, pushforwardCompIso_hom_eq]
  exact derivedCompositionIso_assoc
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) g)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) h)

/-- The component form needed to move an invariant-source action through
an additional target direct image. -/
theorem derivedPushforwardCompIso_assoc_app (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ V)
    (A : DerivedSheaves (R := R) X) :
    (derivedPushforwardCompIso R (f ≫ g) h).hom.app A ≫
        (derivedPushforward (R := R) h).map ((derivedPushforwardCompIso R f g).hom.app A) =
      (derivedPushforwardCompIso R f (g ≫ h)).hom.app A ≫
        (derivedPushforwardCompIso R g h).hom.app
          ((derivedPushforward (R := R) f).obj A) := by
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] using
    congrArg (fun α => α.app A) (derivedPushforwardCompIso_assoc R f g h)

end Sheaves

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
