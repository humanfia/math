-- Adapted from this LOT tree, o168, session x0621, commit
-- cef5ba4df072df00552ac81808d60af5e09d0ce8,
-- Submission/Lib/HS304ExactDualityRestriction/DerivedModels.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.RightModels
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

section FullSubcategory
variable (P : ObjectProperty (HomotopyCategory C (.up ℤ)))
    (B : ObjectProperty (DerivedCategory C))
    (hPB : ∀ X : P.FullSubcategory, B (DerivedCategory.Qh.obj X.obj))

/-- Send the selected homotopy models to their actual derived objects. -/
def derivedModelFunctor : P.FullSubcategory ⥤ B.FullSubcategory :=
  ObjectProperty.lift B (P.ι ⋙ DerivedCategory.Qh) hPB

/-- Actual morphisms to a K-injective model are detected before localization,
even when the source complex has unbounded terms. -/
theorem derivedModelFunctor_map_bijective (X Y : P.FullSubcategory)
    [CochainComplex.IsKInjective Y.obj.as] :
    Function.Bijective ((derivedModelFunctor P B hPB).map :
      (X ⟶ Y) → _) := by
  have hQ := CochainComplex.IsKInjective.Qh_map_bijective X.obj Y.obj.as
  exact (B.fullyFaithfulι.homEquiv.symm.bijective).comp
    (hQ.comp P.fullyFaithfulι.homEquiv.bijective)

/-- The right models can be chosen among actual K-injective representatives. -/
def derivedInjectiveModels : ObjectProperty P.FullSubcategory :=
  fun X => CochainComplex.IsKInjective X.obj.as

/-- A concrete K-injective representative for every target is exactly the
essential-surjectivity premise of the right-model localization criterion. -/
theorem derivedInjectiveModels_essSurj
    (h : ∀ Y : B.FullSubcategory, ∃ X : P.FullSubcategory,
      CochainComplex.IsKInjective X.obj.as ∧
        Nonempty (DerivedCategory.Qh.obj X.obj ≅ Y.obj)) :
    ((derivedInjectiveModels P).ι ⋙ derivedModelFunctor P B hPB).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, hX, ⟨e⟩⟩ := h Y
    exact ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk B e⟩⟩

/-- Enough injectives give the required representatives whenever the chosen
homotopy class admits every injective representative whose derived object is selected. -/
theorem derivedInjectiveModels_essSurj_of_enoughInjectives [EnoughInjectives C]
    [B.IsClosedUnderIsomorphisms]
    (hB : ∀ Y : B.FullSubcategory, ∃ a : ℤ, Y.obj.IsGE a)
    (hP : ∀ I : CochainComplex.Plus (InjectiveObject C),
      B ((DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)).obj) →
      P ((HomotopyCategory.quotient C (.up ℤ)).obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj I).obj)) :
    ((derivedInjectiveModels P).ι ⋙ derivedModelFunctor P B hPB).EssSurj := by
  apply derivedInjectiveModels_essSurj
  intro Y
  obtain ⟨a, ha⟩ := hB Y
  let Y' : DerivedCategory.Plus C := ⟨Y.obj, a, ha⟩
  have : Y'.IsGE a := (Y'.isGE_ι_obj_iff a).1 ha
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y' a
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let e' : (DerivedCategory.Plus.Q.obj J).obj ≅ Y.obj := DerivedCategory.Plus.ι.mapIso e
  let X : P.FullSubcategory :=
    ⟨(HomotopyCategory.quotient C (.up ℤ)).obj J.obj, hP I (B.prop_of_iso e'.symm Y.property)⟩
  refine ⟨X, ?_, ⟨(DerivedCategory.quotientCompQhIso C).app J.obj ≪≫ e'⟩⟩
  change CochainComplex.IsKInjective
    (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj)
  infer_instance

variable (I : ObjectProperty P.FullSubcategory)
    (hI : ∀ Y : I.FullSubcategory, CochainComplex.IsKInjective Y.obj.obj.as)
    [(I.ι ⋙ derivedModelFunctor P B hPB).EssSurj]

include hI in
/-- K-injective right models exhibit the selected actual derived category
as a localization of its homotopy model category. -/
theorem derivedModelFunctor_isLocalization :
    (derivedModelFunctor P B hPB).IsLocalization
      ((MorphismProperty.isomorphisms B.FullSubcategory).inverseImage
        (derivedModelFunctor P B hPB)) := by
  apply isLocalization_of_subcategory_rightModels _ I
  intro X Y
  have := hI Y
  exact derivedModelFunctor_map_bijective P B hPB X Y.obj

/-- Denominator-stable coherent biduality on homotopy models gives an actual
coherent biduality on their full derived category. -/
def derivedModelBiduality (D : Biduality P.FullSubcategory)
    (hD : ∀ ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((derivedModelFunctor P B hPB).map f) →
      IsIso ((derivedModelFunctor P B hPB).map (D.map f))) : Biduality B.FullSubcategory := by
  have := derivedModelFunctor_isLocalization P B hPB I hI
  exact localizedBiduality D (derivedModelFunctor P B hPB)
    ((MorphismProperty.isomorphisms B.FullSubcategory).inverseImage
      (derivedModelFunctor P B hPB)) hD

end FullSubcategory

section FullyFaithfulSource
variable {M : Type*} [Category* M] (ι : M ⥤ HomotopyCategory C (.up ℤ))
    [ι.Full] [ι.Faithful] (B : ObjectProperty (DerivedCategory C))
    (hB : ∀ X : M, B (DerivedCategory.Qh.obj (ι.obj X)))

/-- The model source may itself consist of complexes in a full coefficient subcategory. -/
def modelDerivedFunctor : M ⥤ B.FullSubcategory :=
  ObjectProperty.lift B (ι ⋙ DerivedCategory.Qh) hB

/-- A fully faithful model inclusion and K-injective targets give actual Hom detection. -/
theorem modelDerivedFunctor_map_bijective (X Y : M)
    [CochainComplex.IsKInjective (ι.obj Y).as] :
    Function.Bijective ((modelDerivedFunctor ι B hB).map : (X ⟶ Y) → _) := by
  have hQ := CochainComplex.IsKInjective.Qh_map_bijective (ι.obj X) (ι.obj Y).as
  exact B.fullyFaithfulι.homEquiv.symm.bijective.comp
    (hQ.comp (Functor.FullyFaithful.ofFullyFaithful ι).homEquiv.bijective)

omit [ι.Full] [ι.Faithful] in
/-- Explicit right-model representatives give essential surjectivity. -/
theorem modelDerivedFunctor_models_essSurj (T : ObjectProperty M)
    (hT : ∀ Y : B.FullSubcategory, ∃ X : T.FullSubcategory,
      Nonempty (DerivedCategory.Qh.obj (ι.obj X.obj) ≅ Y.obj)) :
    (T.ι ⋙ modelDerivedFunctor ι B hB).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, ⟨e⟩⟩ := hT Y
    exact ⟨X, ⟨ObjectProperty.isoMk B e⟩⟩

variable (T : ObjectProperty M)
    (hT : ∀ Y : T.FullSubcategory, CochainComplex.IsKInjective (ι.obj Y.obj).as)
    [(T.ι ⋙ modelDerivedFunctor ι B hB).EssSurj]

include hT in
/-- This applies directly to bounded-cohomology complexes of flabby sheaves,
whose homotopy inclusion is fully faithful and which admit injective right models. -/
theorem modelDerivedFunctor_isLocalization :
    (modelDerivedFunctor ι B hB).IsLocalization
      ((MorphismProperty.isomorphisms B.FullSubcategory).inverseImage
        (modelDerivedFunctor ι B hB)) := by
  apply isLocalization_of_subcategory_rightModels _ T
  intro X Y
  have := hT Y
  exact modelDerivedFunctor_map_bijective ι B hB X Y.obj

/-- Choose the actual derived weak biduality directly from the model operation. -/
def modelDerivedBiduality (D : Biduality M)
    (hD : ∀ ⦃X Y : M⦄ (f : X ⟶ Y), IsIso ((modelDerivedFunctor ι B hB).map f) →
      IsIso ((modelDerivedFunctor ι B hB).map (D.map f))) : Biduality B.FullSubcategory := by
  have := modelDerivedFunctor_isLocalization ι B hB T hT
  exact localizedBiduality D (modelDerivedFunctor ι B hB)
    ((MorphismProperty.isomorphisms B.FullSubcategory).inverseImage
      (modelDerivedFunctor ι B hB)) hD
end FullyFaithfulSource

end
end Submission.Obl.hs304_local_verdier_theory_exists
