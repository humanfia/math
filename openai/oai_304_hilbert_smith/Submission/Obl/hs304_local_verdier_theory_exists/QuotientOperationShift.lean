import Submission.Obl.hs304_local_verdier_theory_exists.QuotientOperation
import Submission.Obl.hs304_local_verdier_theory_exists.ExactModelDescent
import Mathlib.CategoryTheory.Shift.Localization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
noncomputable section
variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B]
    (P : ObjectProperty C) (Q : ObjectProperty B)
    [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]
    [HasZeroObject Q.FullSubcategory] [HasBinaryBiproducts Q.FullSubcategory]
    (F : P.FullSubcategory ⥤ Q.FullSubcategory) [F.Additive]
    (hBound : ∀ K : (boundedCoefficientModels P).FullSubcategory,
      boundedCoefficientModels Q ((F.mapHomotopyCategory (.up ℤ)).obj K.obj))

local instance operationModelsStableP : (boundedCoefficientModels P).IsStableUnderShift ℤ :=
  boundedCoefficientModels_shiftStable P
local instance operationModelsStableQ : (boundedCoefficientModels Q).IsStableUnderShift ℤ :=
  boundedCoefficientModels_shiftStable Q
local instance operationModelsTriangulatedP : (boundedCoefficientModels P).IsTriangulated :=
  boundedCoefficientModels_isTriangulated P
local instance operationModelsTriangulatedQ : (boundedCoefficientModels Q).IsTriangulated :=
  boundedCoefficientModels_isTriangulated Q

/-- The actual bounded-model operation retains the native covariant shifts. -/
abbrev boundedCoefficientOperationCommShift :
    (boundedCoefficientOperation P Q F hBound).CommShift ℤ := by
  dsimp only [boundedCoefficientOperation]
  infer_instance

/-- Additive coefficient operations preserve the native model triangles. -/
theorem boundedCoefficientOperation_isTriangulated :
    letI := boundedCoefficientOperationCommShift P Q F hBound
    (boundedCoefficientOperation P Q F hBound).IsTriangulated := by
  letI := boundedCoefficientOperationCommShift P Q F hBound
  dsimp only [boundedCoefficientOperation]
  infer_instance

variable (hF : ∀ ⦃I J : CochainComplex P.FullSubcategory ℤ⦄ (g : I ⟶ J),
    IsIso (DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map g)) →
    IsIso (DerivedCategory.Q.map ((Q.ι.mapHomologicalComplex (.up ℤ)).map
      ((F.mapHomologicalComplex (.up ℤ)).map g))))
    [EnoughInjectives C] (hP : ∀ X : C, Injective X → P X)

/-- The localized ordinary operation is shifted using its specified native
model factorization, keeping the existing functor and natural comparison. -/
abbrev derivedCoefficientOperationCommShift :
    (derivedCoefficientOperation P Q F hBound hF hP).CommShift ℤ := by
  letI := boundedCoefficientDerivedFunctor_commShift P
  letI := boundedCoefficientDerivedFunctor_commShift Q
  letI := boundedCoefficientOperationCommShift P Q F hBound
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor P)
  letI : Localization.Lifting (boundedCoefficientDerivedFunctor P) W
      (boundedCoefficientOperation P Q F hBound ⋙ boundedCoefficientDerivedFunctor Q)
      (derivedCoefficientOperation P Q F hBound hF hP) :=
    ⟨derivedCoefficientOperationFac P Q F hBound hF hP⟩
  exact Functor.commShiftOfLocalization (boundedCoefficientDerivedFunctor P) W ℤ
    (boundedCoefficientOperation P Q F hBound ⋙ boundedCoefficientDerivedFunctor Q)
    (derivedCoefficientOperation P Q F hBound hF hP)

/-- The original model comparison obeys these chosen covariant shifts. -/
theorem derivedCoefficientOperationFac_commShift :
    letI := boundedCoefficientDerivedFunctor_commShift P
    letI := boundedCoefficientDerivedFunctor_commShift Q
    letI := boundedCoefficientOperationCommShift P Q F hBound
    letI := derivedCoefficientOperationCommShift P Q F hBound hF hP
    NatTrans.CommShift (derivedCoefficientOperationFac P Q F hBound hF hP).hom ℤ := by
  letI := boundedCoefficientDerivedFunctor_commShift P
  letI := boundedCoefficientDerivedFunctor_commShift Q
  letI := boundedCoefficientOperationCommShift P Q F hBound
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor P)
  letI : Localization.Lifting (boundedCoefficientDerivedFunctor P) W
      (boundedCoefficientOperation P Q F hBound ⋙ boundedCoefficientDerivedFunctor Q)
      (derivedCoefficientOperation P Q F hBound hF hP) :=
    ⟨derivedCoefficientOperationFac P Q F hBound hF hP⟩
  exact NatTrans.commShift_iso_hom_of_localization (boundedCoefficientDerivedFunctor P) W ℤ
    (boundedCoefficientOperation P Q F hBound ⋙ boundedCoefficientDerivedFunctor Q)
    (derivedCoefficientOperation P Q F hBound hF hP)

/-- Exactness descends through the same actual model factorization. -/
theorem derivedCoefficientOperation_isTriangulated :
    letI := derivedCoefficientOperationCommShift P Q F hBound hF hP
    (derivedCoefficientOperation P Q F hBound hF hP).IsTriangulated := by
  letI := boundedCoefficientDerivedFunctor_commShift P
  letI := boundedCoefficientDerivedFunctor_commShift Q
  letI := boundedCoefficientOperationCommShift P Q F hBound
  letI := boundedCoefficientOperation_isTriangulated P Q F hBound
  letI := boundedCoefficientDerivedFunctor_isTriangulated P
  letI := boundedCoefficientDerivedFunctor_isTriangulated Q
  letI := boundedCoefficientDerivedFunctor_mapArrow_essSurj P hP
  letI := derivedCoefficientOperationCommShift P Q F hBound hF hP
  letI := derivedCoefficientOperationFac_commShift P Q F hBound hF hP
  exact Functor.isTriangulated_of_precomp_iso
    (derivedCoefficientOperationFac P Q F hBound hF hP)

end
end Submission.Obl.hs304_local_verdier_theory_exists
