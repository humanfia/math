-- Adapted from this LOT tree, o168, session x0621, commit
-- c96fc1cef6add200aedf52fdb632793d08ec2031,
-- Submission/Lib/HS304ExactDualityRestriction/AdditiveDescent.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedCoefficientBiduality
import Mathlib.CategoryTheory.Adjunction.Additive

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section


section General
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
    (D : Biduality C) [D.functor.Additive] (L : C ⥤ B) [L.Additive]
    (R : B ⥤ C) [R.Additive] (s : R ⋙ L ≅ 𝟭 B)
    (E : Bᵒᵖ ⥤ B) (e : D.functor ⋙ L ≅ L.op ⋙ E)

include D L R s e in
/-- An additive section transports additivity through the specified dual comparison. -/
theorem comparisonDual_additive_of_section : E.Additive := by
  let t : (R.op ⋙ D.functor) ⋙ L ≅ E :=
    Functor.associator R.op D.functor L ≪≫ isoWhiskerLeft R.op e ≪≫
      (Functor.associator R.op L.op E).symm ≪≫
      isoWhiskerRight (Functor.opComp R L).symm E ≪≫
      isoWhiskerRight (NatIso.op s).symm E ≪≫
      isoWhiskerRight (Functor.opId B) E ≪≫ Functor.leftUnitor E
  exact Functor.additive_of_iso t

end General

section Models
variable {C B : Type*} [Category* C] [Category* B] [Preadditive C] [Preadditive B]
    (F : C ⥤ B) [F.Additive] (P : ObjectProperty C)
    (hP : ∀ (X : C) (Y : P.FullSubcategory), Function.Bijective
      (F.map : (X ⟶ Y.obj) → (F.obj X ⟶ F.obj Y.obj)))
    [(P.ι ⋙ F).EssSurj]

/-- The actual right-model selection is additive because it is the right adjoint
of the additive model quotient. -/
theorem rightModels_additive : (rightModels F P hP).Additive :=
  (rightModelAdjunction F (rightModels F P hP) (rightModelsComparison F P hP)
    (fun X Y => hP X ((rightModelsEquivalence F P hP).inverse.obj Y))).right_adjoint_additive

variable (D : Biduality C) [D.functor.Additive]
    (E : Bᵒᵖ ⥤ B) (e : D.functor ⋙ F ≅ F.op ⋙ E)

include F P hP D e in
/-- Right-model Hom detection also transfers additivity to the actual descended operation. -/
theorem comparisonDual_additive_of_rightModels : E.Additive := by
  have := rightModels_additive F P hP
  exact comparisonDual_additive_of_section D F (rightModels F P hP)
    (rightModelsComparison F P hP) E e

end Models

section Bounded
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (P : ObjectProperty C)

/-- The literal bounded model quotient is additive. -/
theorem boundedCoefficientDerivedFunctor_additive : (boundedCoefficientDerivedFunctor P).Additive := by
  dsimp [boundedCoefficientDerivedFunctor, modelDerivedFunctor]
  infer_instance

/-- Actual injective right models detect every Hom into them. -/
theorem boundedCoefficientRightModel_map_bijective
    (X : (boundedCoefficientModels P).FullSubcategory)
    (Y : (boundedCoefficientInjectiveModels P).FullSubcategory) :
    Function.Bijective ((boundedCoefficientDerivedFunctor P).map :
      (X ⟶ Y.obj) → ((boundedCoefficientDerivedFunctor P).obj X ⟶
        (boundedCoefficientDerivedFunctor P).obj Y.obj)) := by
  have : CochainComplex.IsKInjective ((boundedCoefficientModelInclusion P).obj Y.obj).as := Y.property
  exact modelDerivedFunctor_map_bijective (boundedCoefficientModelInclusion P)
    (DerivedCategory.TStructure.t (C := C)).bounded (fun X => X.property) X Y.obj

variable (D : Biduality P.FullSubcategory) [D.functor.Additive] (j : ℕ)
    (hBound : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((oddNormalizedHomotopyBiduality D j).obj X.obj))

/-- The normalized bounded model operation is additive before localization. -/
theorem normalizedCoefficientModelsBiduality_additive :
    (normalizedCoefficientModelsBiduality P D j hBound).functor.Additive := by
  have : (oddNormalizedHomotopyBiduality D j).functor.Additive :=
    mirrorHomotopyFunctor_additive D (2 * j + 3 : ℤ)
  exact restrictedBidualFunctor_additive (oddNormalizedHomotopyBiduality D j) (boundedCoefficientModels P) hBound

variable [EnoughInjectives C] (hP : ∀ X : C, Injective X → P X)
    (hDen : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((normalizedCoefficientModelsBiduality P D j hBound).map f)))

/-- Additivity descends to the same actual normalized bounded derived operation. -/
theorem normalizedBoundedCoefficientBiduality_additive :
    (normalizedBoundedCoefficientBiduality P D j hBound hP hDen).functor.Additive := by
  have := boundedCoefficientDerivedFunctor_isLocalization P hP
  have := boundedCoefficientDerivedFunctor_additive P
  have := boundedCoefficientInjectiveModels_essSurj P hP
  have := normalizedCoefficientModelsBiduality_additive P D j hBound
  exact comparisonDual_additive_of_rightModels (boundedCoefficientDerivedFunctor P)
    (boundedCoefficientInjectiveModels P) (boundedCoefficientRightModel_map_bijective P)
    (normalizedCoefficientModelsBiduality P D j hBound) _
    (localizationDualComparison (normalizedCoefficientModelsBiduality P D j hBound)
      (boundedCoefficientDerivedFunctor P)
      ((MorphismProperty.isomorphisms
        (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
          (boundedCoefficientDerivedFunctor P)) hDen)

variable
    (hRaw : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((homotopyBiduality D).obj X.obj))
    (hRawDen : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((boundedCoefficientHomotopyBiduality P D hRaw).map f)))

/-- The unshifted geometric inputs give additive normalized operations for every odd degree. -/
theorem normalizedBoundedCoefficientBidualityOfUnshifted_additive :
    (normalizedBoundedCoefficientBidualityOfUnshifted P D j hP hRaw hRawDen).functor.Additive :=
  normalizedBoundedCoefficientBiduality_additive P D j
    (normalizedCoefficient_bounds P D j hRaw) hP
    (normalizedCoefficient_denominators P D j hRaw hRawDen)

end Bounded
end
end Submission.Obl.hs304_local_verdier_theory_exists
