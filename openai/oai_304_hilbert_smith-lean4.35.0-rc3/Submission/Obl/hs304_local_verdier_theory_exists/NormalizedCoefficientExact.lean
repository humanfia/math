import Submission.Obl.hs304_local_verdier_theory_exists.ExactModelDescent
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorNativeHomotopyShift
import Submission.Obl.hs304_local_verdier_theory_exists.RestrictedBidualShift
import Submission.Obl.hs304_local_verdier_theory_exists.LocalizedBidualShift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty C) (D : Biduality P.FullSubcategory) [D.functor.Additive] (j : ℕ)
    (hBound : ∀ X : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels P ((oddNormalizedHomotopyBiduality D j).obj X.obj))

local instance normalizedModelsStable : (boundedCoefficientModels P).IsStableUnderShift ℤ :=
  boundedCoefficientModels_shiftStable P

/-- Restrict the same signed native homotopy shifts to all bounded-cohomology models. -/
abbrev normalizedCoefficientModelsCommShift :
    (normalizedCoefficientModelsBiduality P D j hBound).functor.CommShift ℤ := by
  letI := boundedCoefficientModels_shiftStable P
  letI := oddNormalizedNativeHomotopyCommShift D j
  exact restrictedBidualFunctorCommShift (oddNormalizedHomotopyBiduality D j)
    (boundedCoefficientModels P) hBound

/-- Bounded model restriction retains the actual signed mirror evaluation. -/
theorem normalizedCoefficientModels_evaluation_commShift :
    letI := normalizedCoefficientModelsCommShift P D j hBound
    letI := rightOpShiftData (normalizedCoefficientModelsBiduality P D j hBound).functor
    NatTrans.CommShift (normalizedCoefficientModelsBiduality P D j hBound).evaluation ℤ := by
  letI := boundedCoefficientModels_shiftStable P
  letI := oddNormalizedNativeHomotopyCommShift D j
  exact restrictedBiduality_evaluation_commShift (oddNormalizedHomotopyBiduality D j)
    (boundedCoefficientModels P) hBound
    (oddNormalizedHomotopyBiduality_evaluation_native_signed_commShift D j)

section Exact
variable [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]

local instance : (boundedCoefficientModels P).IsTriangulated :=
  boundedCoefficientModels_isTriangulated P

/-- The same normalized operation is triangulated on the actual bounded model source. -/
theorem normalizedCoefficientModels_isTriangulated :
    letI := normalizedCoefficientModelsCommShift P D j hBound
    (normalizedCoefficientModelsBiduality P D j hBound).functor.IsTriangulated := by
  letI := oddNormalizedNativeHomotopyCommShift D j
  letI : (oddNormalizedHomotopyBiduality D j).functor.IsTriangulated :=
    mirrorHomotopyFunctor_native_isTriangulated D (2 * j + 3 : ℤ)
  letI := normalizedCoefficientModelsCommShift P D j hBound
  dsimp only [normalizedCoefficientModelsBiduality, restrictedBiduality,
    restrictedBidualFunctor]
  infer_instance

variable [EnoughInjectives C]
    (hP : ∀ X : C, Injective X → P X)
    (hD : ∀ ⦃X Y : (boundedCoefficientModels P).FullSubcategory⦄ (f : X ⟶ Y),
      IsIso ((boundedCoefficientDerivedFunctor P).map f) →
      IsIso ((boundedCoefficientDerivedFunctor P).map
        ((normalizedCoefficientModelsBiduality P D j hBound).map f)))

/-- The localized operation uses exactly the model's normalized signed data. -/
abbrev normalizedBoundedCoefficientCommShift :
    (normalizedBoundedCoefficientBiduality P D j hBound hP hD).functor.CommShift ℤ := by
  letI := normalizedCoefficientModelsCommShift P D j hBound
  letI := boundedCoefficientDerivedFunctor_commShift P
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  exact localizationDualCommShift (normalizedCoefficientModelsBiduality P D j hBound)
    (boundedCoefficientDerivedFunctor P)
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor P)) hD

/-- Localizing the actual model evaluation preserves its canonical shift equation. -/
theorem normalizedBoundedCoefficient_evaluation_commShift :
    letI := normalizedBoundedCoefficientCommShift P D j hBound hP hD
    letI := rightOpShiftData (normalizedBoundedCoefficientBiduality P D j hBound hP hD).functor
    NatTrans.CommShift (normalizedBoundedCoefficientBiduality P D j hBound hP hD).evaluation ℤ := by
  letI := normalizedCoefficientModelsCommShift P D j hBound
  letI := boundedCoefficientDerivedFunctor_commShift P
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  exact localizedBiduality_evaluation_commShift
    (normalizedCoefficientModelsBiduality P D j hBound) (boundedCoefficientDerivedFunctor P)
    ((MorphismProperty.isomorphisms
      (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
        (boundedCoefficientDerivedFunctor P)) hD
    (normalizedCoefficientModels_evaluation_commShift P D j hBound)

/-- First-triangle exactness descends through the actual bounded model quotient. -/
theorem normalizedBoundedCoefficient_isTriangulated :
    letI := normalizedBoundedCoefficientCommShift P D j hBound hP hD
    (normalizedBoundedCoefficientBiduality P D j hBound hP hD).functor.IsTriangulated := by
  letI := normalizedCoefficientModelsCommShift P D j hBound
  letI := normalizedCoefficientModels_isTriangulated P D j hBound
  letI := boundedCoefficientDerivedFunctor_commShift P
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor P)
  letI := normalizedBoundedCoefficientCommShift P D j hBound hP hD
  letI := localizationDualComparison_commShift (normalizedCoefficientModelsBiduality P D j hBound)
    (boundedCoefficientDerivedFunctor P) W hD
  exact boundedCoefficientComparison_isTriangulated P hP
    (normalizedCoefficientModelsBiduality P D j hBound)
    (normalizedBoundedCoefficientBiduality P D j hBound hP hD).functor
    (localizationDualComparison (normalizedCoefficientModelsBiduality P D j hBound)
      (boundedCoefficientDerivedFunctor P) W hD)

end Exact
end
end Submission.Obl.hs304_local_verdier_theory_exists
