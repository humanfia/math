import Submission.Obl.hs304_local_verdier_theory_exists.NativePushComparison
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.NativeDerived
import Mathlib.CategoryTheory.Localization.Opposite

/-! The actual native total contravariant derived functor is determined
naturally by its comparison on bounded-below injective models. This is the
contravariant counterpart of NativePushComparison, with the same model equivalence.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Functor Opposite
open CompactSectionModels

noncomputable section

/-- Reverse a natural isomorphism valued in an opposite category. -/
def contravariantLeftOpIso {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ Bᵒᵖ} (e : F ≅ G) : G.leftOp ≅ F.leftOp :=
  NatIso.ofComponents (fun X => (e.app X.unop).unop)
    (fun {X Y} f => (NatTrans.leftOp e.hom).naturality f)

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B] [EnoughInjectives C]
    (F : Cᵒᵖ ⥤ B) [F.Additive]

local instance nativeContravariantHomotopyAdditive :
    (contravariantHomotopyFunctor F).Additive := contravariantHomotopyFunctor_additive F
local instance nativeContravariantSourceAdditive :
    (contravariantHomotopyToDerived F).Additive := by
  dsimp [contravariantHomotopyToDerived]
  infer_instance

/-- On the actual injective model category, the specified native total-derived
unit is a natural isomorphism. -/
def nativeContravariantInjectiveComparison :
    (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ contravariantHomotopyToDerived F ≅
      injectiveDerivedPlus ⋙ (totalContravariantDerivedFunctor F).rightOp := by
  let α := whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus
    (totalContravariantDerivedUnit F)
  haveI (K : HomotopyCategory.Plus (InjectiveObject C)) : IsIso (α.app K) := by
    dsimp [α, totalContravariantDerivedUnit]
    infer_instance
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  exact asIso α ≪≫ (Functor.associator _ _ _).symm

/-- The literal termwise contravariant image of a restricted injective model. -/
def termwiseInjectiveContravariantImage
    (P : ObjectProperty (DerivedCategory.Plus C)) :
    ((P.inverseImage (injectiveDerivedPlus (C := C))).FullSubcategory)ᵒᵖ ⥤ DerivedCategory B :=
  ((P.inverseImage (injectiveDerivedPlus (C := C))).ι ⋙
    (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ contravariantHomotopyToDerived F).leftOp

/-- The same natural unit comparison holds on every selected derived class. -/
def nativeContravariantRestrictedInjectiveComparison
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms] :
    termwiseInjectiveContravariantImage F P ≅
      (injectiveModelEquivalence P).functor.op ⋙ P.ι.op ⋙
        totalContravariantDerivedFunctor F :=
  contravariantLeftOpIso
    (isoWhiskerLeft (P.inverseImage (injectiveDerivedPlus (C := C))).ι
      (nativeContravariantInjectiveComparison F)).symm

/-- Agreement on these actual injective models gives a natural comparison
with the specified native total contravariant derived functor. -/
def nativeContravariantComparisonOfInjectives
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    (H : P.FullSubcategoryᵒᵖ ⥤ DerivedCategory B)
    (e : (injectiveModelEquivalence P).functor.op ⋙ H ≅
      termwiseInjectiveContravariantImage F P) :
    H ≅ P.ι.op ⋙ totalContravariantDerivedFunctor F :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((whiskeringLeft _ _ _).obj (injectiveModelEquivalence P).functor.op)).preimageIso
      (e ≪≫ nativeContravariantRestrictedInjectiveComparison F P)

/-- The same injective comparison identifies an output-shifted native operation. -/
def nativeContravariantComparisonOfShiftedInjectives
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    (n : ℤ) (H : P.FullSubcategoryᵒᵖ ⥤ DerivedCategory B)
    (e : (injectiveModelEquivalence P).functor.op ⋙ H ≅
      termwiseInjectiveContravariantImage F P ⋙ shiftFunctor (DerivedCategory B) n) :
    H ≅ P.ι.op ⋙ totalContravariantDerivedFunctor F ⋙ shiftFunctor (DerivedCategory B) n :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((whiskeringLeft _ _ _).obj (injectiveModelEquivalence P).functor.op)).preimageIso
      (e ≪≫ isoWhiskerRight (nativeContravariantRestrictedInjectiveComparison F P)
        (shiftFunctor (DerivedCategory B) n))

/-- Only the two structural squares on bounded-below injective models are
required; no objectwise comparison is promoted to a natural one. -/
def nativeContravariantComparisonOfModelFactorization
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    {M : Type*} [Category* M] (Q : M ⥤ P.FullSubcategory)
    (S : Mᵒᵖ ⥤ DerivedCategory B) (H : P.FullSubcategoryᵒᵖ ⥤ DerivedCategory B)
    (fac : Q.op ⋙ H ≅ S)
    (J : (P.inverseImage (injectiveDerivedPlus (C := C))).FullSubcategory ⥤ M)
    (s : J ⋙ Q ≅ (injectiveModelEquivalence P).functor)
    (t : J.op ⋙ S ≅ termwiseInjectiveContravariantImage F P) :
    H ≅ P.ι.op ⋙ totalContravariantDerivedFunctor F :=
  nativeContravariantComparisonOfInjectives F P H
    (isoWhiskerRight (NatIso.op s ≪≫ Functor.opComp J Q) H ≪≫ Functor.associator J.op Q.op H ≪≫
      isoWhiskerLeft J.op fac ≪≫ t)

end
end Submission.Obl.hs304_local_verdier_theory_exists
