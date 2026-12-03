-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedComposition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Composition of actual bounded-below right-derived functors under an
acyclicity comparison on the images of injective complexes. -/

namespace Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- A canonical composite derived unit is invertible on injectives if the
second unit is invertible on their images, without assuming F preserves injectives. -/
theorem derivedCompositionUnit_isIso_of_acyclic
    (hG : ∀ I : HomotopyCategory.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnith.app
        (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))))
    (I : HomotopyCategory.Plus (InjectiveObject C)) :
    IsIso ((derivedCompositionUnit F G).app
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I)) := by
  have := hG I
  have : IsIso (F.rightDerivedFunctorPlusUnith.app
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I)) := inferInstance
  dsimp only [derivedCompositionUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

omit [HasDerivedCategory C] [EnoughInjectives C] in
/-- The cochain-level unit criterion supplies the same criterion on the
injective homotopy derivability structure. -/
theorem derivedComposition_acyclic_of_cochainUnit
    (hG : ∀ K : CochainComplex.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))))
    (I : HomotopyCategory.Plus (InjectiveObject C)) :
    IsIso (G.rightDerivedFunctorPlusUnith.app
      (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I))) := by
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := HomotopyCategory.Plus.quotient (InjectiveObject C)) I
  let e' :
      F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient (InjectiveObject C)).obj K)) ≅
      F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj I) :=
    F.mapHomotopyCategoryPlus.mapIso ((InjectiveObject.ι C).mapHomotopyCategoryPlus.mapIso e)
  rw [← NatTrans.isIso_app_iff_of_iso G.rightDerivedFunctorPlusUnith e']
  have h := hG K
  rw [Functor.rightDerivedFunctorPlusUnit_app] at h
  have h₁ := (isIso_comp_left_iff _ _).mp h
  have h₂ := (isIso_comp_left_iff _ _).mp h₁
  exact (isIso_comp_right_iff _ _).mp h₂

/-- A genuine derived-composition isomorphism from the actual unit on
F-images of bounded-below injective complexes. -/
noncomputable def derivedCompositionIsoOfAcyclic
    (hG : ∀ K : CochainComplex.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)))) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (derivedCompositionUnit F G) (HomotopyCategory.Plus.quasiIso C) :=
    (HomotopyCategory.Plus.localizerMorphism_derives
      ((F ⋙ G).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)).isRightDerivedFunctor_of_isIso
        (derivedCompositionUnit F G)
        (derivedCompositionUnit_isIso_of_acyclic F G (derivedComposition_acyclic_of_cochainUnit F G hG))
  exact Functor.rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnith
    (derivedCompositionUnit F G) (HomotopyCategory.Plus.quasiIso C)

/-- In particular postcomposition with any functor whose total derived unit
is invertible commutes with deriving, including exact additive functors. -/
noncomputable def derivedCompositionIsoOfExactRight [IsIso G.rightDerivedFunctorPlusUnit] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  derivedCompositionIsoOfAcyclic F G (fun _ => inferInstance)

end Submission.Lib.HS304DerivedSheaves
