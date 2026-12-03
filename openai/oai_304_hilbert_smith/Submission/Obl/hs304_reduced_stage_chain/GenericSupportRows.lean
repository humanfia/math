import Submission.Obl.hs304_reduced_stage_chain.LocalizationRows

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

variable {C₁ C₂ : Type 1} [Category.{1} C₁] [Category.{1} C₂]
  [Preadditive C₁] [Preadditive C₂] [HasShift C₁ ℤ] [HasShift C₂ ℤ]
  [HasZeroObject C₁] [HasZeroObject C₂]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [Pretriangulated C₁] [Pretriangulated C₂] [IsTriangulated C₁] [IsTriangulated C₂]
  (D₁ : Duality C₁) (hD₁ : D₁.IsExact) (D₂ : Duality C₂) (hD₂ : D₂.IsExact)
  (P₁ : ObjectProperty C₁) [P₁.IsTriangulated] [P₁.IsStableUnderRetracts]
  (P₂ : ObjectProperty C₂) [P₂.IsTriangulated] [P₂.IsStableUnderRetracts]
  (hP₁ : ∀ X, P₁ X → P₁ (D₁.obj X)) (hP₂ : ∀ X, P₂ X → P₂ (D₂.obj X))
  (F : ExactDualityFunctor D₁ D₂) (hF : ∀ X, P₁ X → P₂ (F.functor.obj X))

/-- A record of the two canonical support localization rows. Keeping its
definition abstract avoids expanding concrete sheaf-category instances. -/
structure SupportLocalizationRows where
  deltaTrue : WittGroup (Verdier.nativeQuotientDuality P₁ D₁ hD₁ hP₁) →+
    WittGroup (neighborDuality (SupportDuality.restrictedDuality D₁ P₁ hP₁)
      (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁))
  deltaFalse : WittGroup (Verdier.nativeQuotientDuality P₂ D₂ hD₂ hP₂) →+
    WittGroup (neighborDuality (SupportDuality.restrictedDuality D₂ P₂ hP₂)
      (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂))
  exactTrueK : Function.Exact
    (nativeMapWittGroup (SupportDuality.restrictedExactInclusion D₁ P₁ hP₁))
    (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₁ D₁ hD₁ hP₁))
  exactTrueQ : Function.Exact (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₁ D₁ hD₁ hP₁)) deltaTrue
  rangeTrue : BoundaryRange (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁) hD₁
    (SupportDuality.restrictedExactInclusion D₁ P₁ hP₁) deltaTrue
  exactFalseK : Function.Exact
    (nativeMapWittGroup (SupportDuality.restrictedExactInclusion D₂ P₂ hP₂))
    (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₂ D₂ hD₂ hP₂))
  exactFalseQ : Function.Exact (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₂ D₂ hD₂ hP₂)) deltaFalse
  rangeFalse : BoundaryRange (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂) hD₂
    (SupportDuality.restrictedExactInclusion D₂ P₂ hP₂) deltaFalse
  natural : ∀ x, nativeMapWittGroup
    (neighborFunctor (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁)
      (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂)
      (restrictedExactFunctor P₁ P₂ D₁ hP₁ D₂ hP₂ F hF)) (deltaTrue x) =
    deltaFalse (nativeMapWittGroup (Verdier.nativeQuotientMap P₁ P₂ D₁ hD₁ hP₁ D₂ hD₂ hP₂ F hF) x)

theorem supportLocalizationRows_of_rows (rows : LocalizationRows)
    (X₁ X₂ : TopCat.{0}) (E₁ : C₁ ⥤ Ambient X₁) (E₂ : C₂ ⥤ Ambient X₂)
    [E₁.CommShift ℤ] [E₂.CommShift ℤ] [E₁.Additive] [E₂.Additive]
    [E₁.IsTriangulated] [E₂.IsTriangulated]
    [E₁.Full] [E₁.Faithful] [E₂.Full] [E₂.Faithful] :
    Nonempty (SupportLocalizationRows D₁ hD₁ D₂ hD₂ P₁ P₂ hP₁ hP₂ F hF) := by
  obtain ⟨δ₁, δ₂, h₁, h₂, h₃, h₄, h₅, h₆, hn⟩ :=
    nativeSupportLocalizationRows D₁ hD₁ D₂ hD₂ P₁ P₂ hP₁ hP₂ F hF rows X₁ X₂ E₁ E₂
  exact ⟨⟨δ₁, δ₂, h₁, h₂, h₃, h₄, h₅, h₆, hn⟩⟩

end
end Submission.Obl.hs304_reduced_stage_chain
