-- Adapted from this LOT tree, o168, session x0621, commit
-- cef5ba4df072df00552ac81808d60af5e09d0ce8,
-- Submission/Lib/HS304ExactDualityRestriction/BoundedCoefficientBiduality.lean.
-- Adapted from: here:o168
import Submission.Obl.hs304_local_verdier_theory_exists.HomotopyBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.DerivedModels
import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedBiduality
import Mathlib.Algebra.Homology.FullSubcategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty C)

/-- The actual homotopy inclusion of coefficient models is fully faithful. -/
abbrev coefficientModelInclusion : HomotopyCategory P.FullSubcategory (.up ℤ) ⥤
    HomotopyCategory C (.up ℤ) := P.ι.mapHomotopyCategory (.up ℤ)


/-- Cohomological boundedness is imposed after the actual coefficient inclusion. -/
def boundedCoefficientModels : ObjectProperty (HomotopyCategory P.FullSubcategory (.up ℤ)) :=
  (DerivedCategory.TStructure.t (C := C)).bounded.inverseImage
    (coefficientModelInclusion P ⋙ DerivedCategory.Qh)

abbrev boundedCoefficientModelInclusion : (boundedCoefficientModels P).FullSubcategory ⥤
    HomotopyCategory C (.up ℤ) :=
  (boundedCoefficientModels P).ι ⋙ coefficientModelInclusion P

def boundedCoefficientDerivedFunctor : (boundedCoefficientModels P).FullSubcategory ⥤
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory :=
  modelDerivedFunctor (boundedCoefficientModelInclusion P) (DerivedCategory.TStructure.t (C := C)).bounded
    (fun X => X.property)

/-- These are cohomological bounds, so they are stable under every native shift. -/
theorem boundedCoefficientModels_shiftStable :
    (boundedCoefficientModels P).IsStableUnderShift ℤ := by
  dsimp [boundedCoefficientModels, coefficientModelInclusion]
  infer_instance

/-- The chosen right models have K-injective actual coefficient complexes. -/
def boundedCoefficientInjectiveModels : ObjectProperty (boundedCoefficientModels P).FullSubcategory :=
  fun X => CochainComplex.IsKInjective ((boundedCoefficientModelInclusion P).obj X).as

/-- A coefficient class containing injectives has enough right models for all
bounded actual derived objects. Its model complexes need not have bounded terms. -/
theorem boundedCoefficientInjectiveModels_essSurj [EnoughInjectives C]
    (hP : ∀ X : C, Injective X → P X) :
    ((boundedCoefficientInjectiveModels P).ι ⋙ boundedCoefficientDerivedFunctor P).EssSurj := by
  apply modelDerivedFunctor_models_essSurj
  intro Y
  obtain ⟨a, ha⟩ := Y.property.1
  let Y' : DerivedCategory.Plus C := ⟨Y.obj, a, ha⟩
  have : Y'.IsGE a := (Y'.isGE_ι_obj_iff a).1 ha
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y' a
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let K := HomologicalComplex.liftObjectProperty P J.obj
    (fun n => hP _ (by change Injective ((InjectiveObject.ι C).obj (I.obj.X n)); infer_instance))
  let e' : DerivedCategory.Qh.obj
      ((coefficientModelInclusion P).obj ((HomotopyCategory.quotient _ (.up ℤ)).obj K)) ≅ Y.obj :=
    (DerivedCategory.quotientCompQhIso C).app J.obj ≪≫ DerivedCategory.Plus.ι.mapIso e
  let X : (boundedCoefficientModels P).FullSubcategory :=
    ⟨(HomotopyCategory.quotient _ (.up ℤ)).obj K,
      (DerivedCategory.TStructure.t (C := C)).bounded.prop_of_iso e'.symm Y.property⟩
  refine ⟨⟨X, ?_⟩, ⟨e'⟩⟩
  change CochainComplex.IsKInjective
    (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj I.obj)
  infer_instance

/-- The actual quotient of bounded-cohomology coefficient models is a localization. -/
theorem boundedCoefficientDerivedFunctor_isLocalization [EnoughInjectives C]
    (hP : ∀ X : C, Injective X → P X) :
    (boundedCoefficientDerivedFunctor P).IsLocalization
      ((MorphismProperty.isomorphisms
        (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
          (boundedCoefficientDerivedFunctor P)) := by
  have : ((boundedCoefficientInjectiveModels P).ι ⋙
      modelDerivedFunctor (boundedCoefficientModelInclusion P)
        (DerivedCategory.TStructure.t (C := C)).bounded (fun X => X.property)).EssSurj :=
    boundedCoefficientInjectiveModels_essSurj P hP
  exact modelDerivedFunctor_isLocalization (boundedCoefficientModelInclusion P)
    (DerivedCategory.TStructure.t (C := C)).bounded (fun X => X.property)
    (boundedCoefficientInjectiveModels P) (fun X => X.property)

variable (D : Biduality P.FullSubcategory) [D.functor.Additive]
    (hBound : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((homotopyBiduality D).obj X.obj))

/-- The actual coherent homotopy evaluation, restricted by cohomological bounds. -/
def boundedCoefficientHomotopyBiduality : Biduality (boundedCoefficientModels P).FullSubcategory :=
  restrictedBiduality (homotopyBiduality D) (boundedCoefficientModels P) hBound

/-- Boundedness and preservation of quasi-isomorphisms descend the original
coherent model evaluation to an actual weak duality on bounded derived objects. -/
def boundedCoefficientBiduality [EnoughInjectives C]
    (hP : ∀ X : C, Injective X → P X)
    (hD : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((boundedCoefficientHomotopyBiduality P D hBound).map f))) :
    Biduality (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory := by
  have := boundedCoefficientDerivedFunctor_isLocalization P hP
  exact localizedBiduality (boundedCoefficientHomotopyBiduality P D hBound)
    (boundedCoefficientDerivedFunctor P)
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor P)) hD

end
end Submission.Obl.hs304_local_verdier_theory_exists
