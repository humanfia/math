-- Adapted from: here:o004
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Composition of bounded-below derived functors when the first functor
preserves injective objects. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- An actual natural isomorphism induces an isomorphism of the chosen derived functors. -/
noncomputable def derivedPlusNatIso {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive]
    (e : F₁ ≅ F₂) : F₁.rightDerivedFunctorPlus ≅ F₂.rightDerivedFunctorPlus where
  hom := e.hom.rightDerivedFunctorPlus
  inv := e.inv.rightDerivedFunctorPlus
  hom_inv_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id]

/-- The derived identity functor is canonically isomorphic to the identity. -/
noncomputable def derivedIdentityIso (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] [EnoughInjectives C] :
    (𝟭 C).rightDerivedFunctorPlus ≅ 𝟭 (DerivedCategory.Plus C) := by
  let α : (𝟭 C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ 𝟭 (DerivedCategory.Plus C) := 𝟙 _
  letI : (𝟭 (DerivedCategory.Plus C)).IsRightDerivedFunctor α (CochainComplex.Plus.quasiIso C) :=
    Functor.isRightDerivedFunctor_of_inverts _ _ (Iso.refl _)
  exact Functor.rightDerivedUnique _ _ (𝟭 C).rightDerivedFunctorPlusUnit α
    (CochainComplex.Plus.quasiIso C)

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The comparison for the composite is formed from the two actual derived units. -/
noncomputable def derivedCompositionUnit :
    (F ⋙ G).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
  (isoWhiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).symm
    DerivedCategory.Plus.Qh).hom ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

variable [F.PreservesInjectiveObjects]

/-- The composite unit is invertible on the injective derivability structure. -/
theorem derivedCompositionUnit_isIso (I : HomotopyCategory.Plus (InjectiveObject C)) :
    IsIso ((derivedCompositionUnit F G).app
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I)) := by
  let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I
  have (n : ℤ) : Injective ((F.mapHomotopyCategoryPlus.obj K).obj.as.X n) := by
    change Injective (F.obj (K.obj.as.X n))
    infer_instance
  have : IsIso (F.rightDerivedFunctorPlusUnith.app K) := by dsimp [K]; infer_instance
  have : IsIso (G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K)) :=
    inferInstance
  change IsIso ((derivedCompositionUnit F G).app K)
  dsimp only [derivedCompositionUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

scoped instance derivedComposition_isRightDerivedFunctor :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (derivedCompositionUnit F G) (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives
    ((F ⋙ G).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)).isRightDerivedFunctor_of_isIso
      (derivedCompositionUnit F G) (derivedCompositionUnit_isIso F G)

/-- Derived direct images therefore compose whenever direct image preserves injectives. -/
noncomputable def derivedCompositionIso :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnith
    (derivedCompositionUnit F G) (HomotopyCategory.Plus.quasiIso C)

end Submission.Lib.HS304DerivedSheaves
