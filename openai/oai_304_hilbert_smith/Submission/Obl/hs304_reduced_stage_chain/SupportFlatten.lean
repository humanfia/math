import Submission.Obl.hs304_reduced_stage_chain.NativeRestriction
import Submission.Obl.hs304_reduced_stage_chain.NativeWittEquivalence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) (Q R : ObjectProperty C) [Q.IsTriangulated] [R.IsTriangulated]
  (hQ : ∀ X, Q X → Q (D.obj X)) (hR : ∀ X, R X → R (D.obj X))
  (P : ObjectProperty Q.FullSubcategory) [P.IsTriangulated]
  (hP : ∀ X, P X → P ((SupportDuality.restrictedDuality D Q hQ).obj X))
  (hPR : ∀ A, P A → R A.obj)

/-- Forget a duplicated full-subcategory wrapper, retaining the same object
and all its actual ambient morphisms. -/
def flattenSupportCarrier : P.FullSubcategory ⥤ R.FullSubcategory :=
  R.lift (P.ι ⋙ Q.ι) (fun A => hPR A.obj A.property)

local instance flattenSupportCarrier_full : (flattenSupportCarrier Q R P hPR).Full := by
  dsimp [flattenSupportCarrier]
  infer_instance
local instance flattenSupportCarrier_faithful : (flattenSupportCarrier Q R P hPR).Faithful := by
  dsimp [flattenSupportCarrier]
  infer_instance

/-- If the direct support has the displayed nested realization, flattening
is an equivalence of the actual object carriers. -/
theorem flattenSupportCarrier_isEquivalence (hRQ : R ≤ Q)
    (hRP : ∀ (A : C) (hA : R A), P ⟨A, hRQ A hA⟩) :
    (flattenSupportCarrier Q R P hPR).IsEquivalence := by
  let F := flattenSupportCarrier Q R P hPR
  letI : F.Full := flattenSupportCarrier_full Q R P hPR
  letI : F.Faithful := flattenSupportCarrier_faithful Q R P hPR
  haveI : F.EssSurj := ⟨fun A =>
    ⟨⟨⟨A.obj, hRQ _ A.property⟩, hRP A.obj A.property⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- The actual carrier equivalence, with its displayed inverse support proof. -/
def flattenSupportEquivalence (hRQ : R ≤ Q)
    (hRP : ∀ (A : C) (hA : R A), P ⟨A, hRQ A hA⟩) :
    P.FullSubcategory ≌ R.FullSubcategory := by
  let F := flattenSupportCarrier Q R P hPR
  letI : F.IsEquivalence := flattenSupportCarrier_isEquivalence Q R P hPR hRQ hRP
  exact F.asEquivalence

/-- Flattening respects the actual duality comparison, reflected through
its prescribed ambient inclusion. -/
def flattenSupportFunctor :
    ExactDualityFunctor
      (SupportDuality.restrictedDuality (SupportDuality.restrictedDuality D Q hQ) P hP)
      (SupportDuality.restrictedDuality D R hR) :=
  reflectExact (SupportDuality.restrictedExactInclusion D R hR) R.fullyFaithfulι
    (flattenSupportCarrier Q R P hPR)
    (composeExact
      (SupportDuality.restrictedExactInclusion (SupportDuality.restrictedDuality D Q hQ) P hP)
      (SupportDuality.restrictedExactInclusion D Q hQ))
    (R.liftCompιIso _ _)

/-- The full pairing-compatible ambient square for flattening. -/
def flattenSupportComparison : DualityFunctor.CompatibleIso
    ((flattenSupportFunctor D Q R hQ hR P hP hPR).toDualityFunctor.comp
      (SupportDuality.restrictedExactInclusion D R hR).toDualityFunctor)
    (composeExact
      (SupportDuality.restrictedExactInclusion (SupportDuality.restrictedDuality D Q hQ) P hP)
      (SupportDuality.restrictedExactInclusion D Q hQ)).toDualityFunctor :=
  reflectDualityFunctorComparison
    (SupportDuality.restrictedExactInclusion D R hR).toDualityFunctor R.fullyFaithfulι
    (flattenSupportCarrier Q R P hPR)
    (composeExact
      (SupportDuality.restrictedExactInclusion (SupportDuality.restrictedDuality D Q hQ) P hP)
      (SupportDuality.restrictedExactInclusion D Q hQ)).toDualityFunctor
    (R.liftCompιIso _ _)

/-- Flattening induces an integral Witt equivalence whose forward map
is the prescribed exact class map. -/
def flattenSupportWittEquivalence (hRQ : R ≤ Q)
    (hRP : ∀ (A : C) (hA : R A), P ⟨A, hRQ A hA⟩) :
    WittGroup (SupportDuality.restrictedDuality (SupportDuality.restrictedDuality D Q hQ) P hP) ≃+
      WittGroup (SupportDuality.restrictedDuality D R hR) := by
  haveI : (flattenSupportFunctor D Q R hQ hR P hP hPR).functor.IsEquivalence :=
    flattenSupportCarrier_isEquivalence Q R P hPR hRQ hRP
  exact nativeWittEquivalence (flattenSupportFunctor D Q R hQ hR P hP hPR)

end
end Submission.Obl.hs304_reduced_stage_chain
