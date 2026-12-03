import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedEmbeddings
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! Natural comparison with the actual derived functor via injective models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Functor

noncomputable section

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
  [HasDerivedCategory C] [HasDerivedCategory B] [EnoughInjectives C]

/-- The literal bounded-below homotopy injective model functor. -/
def injectiveDerivedPlus : HomotopyCategory.Plus (InjectiveObject C) ⥤ DerivedCategory.Plus C :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

/-- Localization detects all maps between these actual injective models. -/
def injectiveDerivedPlusFullyFaithful : (injectiveDerivedPlus (C := C)).FullyFaithful := by
  apply Classical.choice
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
  intro X Y
  have hY :=
    Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedFaithful.mappedInjectives_isKInjective
      (𝟭 C) Y
  exact (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective _ _ hY).comp
    ((Functor.FullyFaithful.ofFullyFaithful
      (InjectiveObject.ι C).mapHomotopyCategoryPlus).map_bijective X Y)

/-- These models cover the entire actual bounded-below derived category. -/
def injectiveDerivedPlusEquivalence : HomotopyCategory.Plus (InjectiveObject C) ≌
    DerivedCategory.Plus C := by
  let h := injectiveDerivedPlusFullyFaithful (C := C)
  letI := h.full
  letI := h.faithful
  letI : (injectiveDerivedPlus (C := C)).EssSurj := by
    dsimp [injectiveDerivedPlus]
    infer_instance
  letI : (injectiveDerivedPlus (C := C)).IsEquivalence := {}
  exact (injectiveDerivedPlus (C := C)).asEquivalence

/-- The native total-derived unit is a NATURAL isomorphism on injective models. -/
def nativeDerivedInjectiveComparison (F : C ⥤ B) [F.Additive] :
    (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ≅
      injectiveDerivedPlus ⋙ F.rightDerivedFunctorPlus := by
  let α := whiskerLeft (InjectiveObject.ι C).mapHomotopyCategoryPlus
    F.rightDerivedFunctorPlusUnith
  haveI (K : HomotopyCategory.Plus (InjectiveObject C)) : IsIso (α.app K) := by
    dsimp [α]
    infer_instance
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  exact asIso α ≪≫ (Functor.associator _ _ _).symm

/-- Restrict the literal injective-model equivalence to any isomorphism-closed
class, in particular the bounded actual derived sheaves. -/
def injectiveModelEquivalence (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsClosedUnderIsomorphisms] :
    (P.inverseImage (injectiveDerivedPlus (C := C))).FullSubcategory ≌ P.FullSubcategory :=
  (injectiveDerivedPlusEquivalence (C := C)).congrFullSubcategory rfl

/-- The ordinary termwise direct image, localized after taking an injective model. -/
def termwiseInjectiveImage (F : C ⥤ B) [F.Additive]
    (P : ObjectProperty (DerivedCategory.Plus C)) :
    (P.inverseImage (injectiveDerivedPlus (C := C))).FullSubcategory ⥤
      DerivedCategory.Plus B :=
  (P.inverseImage (injectiveDerivedPlus (C := C))).ι ⋙
    ((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh))

/-- On the same restricted family, the native computation remains natural. -/
def nativeDerivedRestrictedInjectiveComparison (F : C ⥤ B) [F.Additive]
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms] :
    termwiseInjectiveImage F P ≅
      (injectiveModelEquivalence P).functor ⋙ (P.ι ⋙ F.rightDerivedFunctorPlus) :=
  isoWhiskerLeft _ (nativeDerivedInjectiveComparison F) ≪≫
    (Functor.associator _ _ _).symm

/-- Agreement on actual injective models gives a natural comparison with the
native total right-derived functor on the whole class. -/
def nativeDerivedComparisonOfInjectives (F : C ⥤ B) [F.Additive]
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    (H : P.FullSubcategory ⥤ DerivedCategory.Plus B)
    (e : (injectiveModelEquivalence P).functor ⋙ H ≅ termwiseInjectiveImage F P) :
    H ≅ P.ι ⋙ F.rightDerivedFunctorPlus :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((whiskeringLeft _ _ _).obj (injectiveModelEquivalence P).functor)).preimageIso
      (e ≪≫ nativeDerivedRestrictedInjectiveComparison F P)

/-- The actual model-comparison equation, retained by full precomposition. -/
theorem nativeDerivedComparisonOfInjectives_precomp (F : C ⥤ B) [F.Additive]
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    (H : P.FullSubcategory ⥤ DerivedCategory.Plus B)
    (e : (injectiveModelEquivalence P).functor ⋙ H ≅ termwiseInjectiveImage F P) :
    whiskerLeft (injectiveModelEquivalence P).functor
      (nativeDerivedComparisonOfInjectives F P H e).hom =
        (e ≪≫ nativeDerivedRestrictedInjectiveComparison F P).hom :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((whiskeringLeft _ _ _).obj (injectiveModelEquivalence P).functor)).map_preimage _

/-- A localization construction only needs to agree on its injective models;
no objectwise comparison is extended by a choice of naturality. -/
def nativeDerivedComparisonOfModelFactorization (F : C ⥤ B) [F.Additive]
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    {M : Type*} [Category* M] (Q : M ⥤ P.FullSubcategory)
    (S : M ⥤ DerivedCategory.Plus B) (H : P.FullSubcategory ⥤ DerivedCategory.Plus B)
    (fac : Q ⋙ H ≅ S)
    (J : (P.inverseImage (injectiveDerivedPlus (C := C))).FullSubcategory ⥤ M)
    (s : J ⋙ Q ≅ (injectiveModelEquivalence P).functor)
    (t : J ⋙ S ≅ termwiseInjectiveImage F P) : H ≅ P.ι ⋙ F.rightDerivedFunctorPlus :=
  nativeDerivedComparisonOfInjectives F P H
    (isoWhiskerRight s.symm H ≪≫ Functor.associator J Q H ≪≫
      isoWhiskerLeft J fac ≪≫ t)

/-- In particular the functor obtained by localization is naturally the native
right-derived functor when the two literal injective-model squares agree. -/
def nativeLocalizedFunctorComparison (F : C ⥤ B) [F.Additive]
    (P : ObjectProperty (DerivedCategory.Plus C)) [P.IsClosedUnderIsomorphisms]
    {M : Type*} [Category* M] (Q : M ⥤ P.FullSubcategory)
    (W : MorphismProperty M) [Q.IsLocalization W]
    (S : M ⥤ DerivedCategory.Plus B) (hS : W.IsInvertedBy S)
    (J : (P.inverseImage (injectiveDerivedPlus (C := C))).FullSubcategory ⥤ M)
    (s : J ⋙ Q ≅ (injectiveModelEquivalence P).functor)
    (t : J ⋙ S ≅ termwiseInjectiveImage F P) :
    Localization.lift S hS Q ≅ P.ι ⋙ F.rightDerivedFunctorPlus :=
  nativeDerivedComparisonOfModelFactorization F P Q S (Localization.lift S hS Q)
    (Localization.fac S hS Q) J s t

section ActualSheafPush

open Submission.Lib.HS304SheafWitt

local instance nativePushDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance nativePushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where
  map_add := by intros; rfl

/-- Specialization to the literal `derivedPush` required by `LocalTheory`.
The geometric model category can contain unbounded-term flabby complexes;
only its injective-model inclusion and its two natural squares are required. -/
def actualDerivedPushComparison {X Y : TopCat.{0}} (f : X ⟶ Y)
    (P : ObjectProperty (Ambient X)) [P.IsClosedUnderIsomorphisms]
    {M : Type*} [Category* M] (Q : M ⥤ P.FullSubcategory)
    (W : MorphismProperty M) [Q.IsLocalization W]
    (S : M ⥤ Ambient Y) (hS : W.IsInvertedBy S)
    (J : (P.inverseImage (injectiveDerivedPlus (C := RealSheaf X))).FullSubcategory ⥤ M)
    (s : J ⋙ Q ≅ (injectiveModelEquivalence P).functor)
    (t : J ⋙ S ≅ termwiseInjectiveImage
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) P) :
    Localization.lift S hS Q ≅ P.ι ⋙ derivedPush f :=
  nativeLocalizedFunctorComparison (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f)
    P Q W S hS J s t

end ActualSheafPush

end
end Submission.Obl.hs304_local_verdier_theory_exists
