import Submission.Obl.hs304_reduced_stage_chain.RestrictionShift
import Submission.Obl.hs304_reduced_stage_chain.Verdier.CoverFunctor
import Submission.Obl.hs304_reduced_stage_chain.Verdier.QuotientMap
import Submission.Lib.HS304PoleRowInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

/-- The essential image of a strictly full subcategory is its original
object property. -/
theorem supportInclusion_essImage {C : Type*} [Category* C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] : P.ι.essImage = P := by
  ext X
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact P.prop_of_iso e Y.property
  · intro hX
    exact ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩

section Pair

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

/-- Apply the supplied natural row theorem to the canonical native support
quotients. Both pairing-compatible squares retain their shift compatibility. -/
theorem nativeSupportLocalizationRows (rows : LocalizationRows)
    (X₁ X₂ : TopCat.{0}) (E₁ : C₁ ⥤ Ambient X₁) (E₂ : C₂ ⥤ Ambient X₂)
    [E₁.CommShift ℤ] [E₂.CommShift ℤ] [E₁.Additive] [E₂.Additive]
    [E₁.IsTriangulated] [E₂.IsTriangulated]
    [E₁.Full] [E₁.Faithful] [E₂.Full] [E₂.Faithful] :
    ∃ (δ₁ : WittGroup (Verdier.nativeQuotientDuality P₁ D₁ hD₁ hP₁) →+
        WittGroup (neighborDuality (SupportDuality.restrictedDuality D₁ P₁ hP₁)
          (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁)))
      (δ₂ : WittGroup (Verdier.nativeQuotientDuality P₂ D₂ hD₂ hP₂) →+
        WittGroup (neighborDuality (SupportDuality.restrictedDuality D₂ P₂ hP₂)
          (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂))),
      Function.Exact (nativeMapWittGroup (SupportDuality.restrictedExactInclusion D₁ P₁ hP₁))
        (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₁ D₁ hD₁ hP₁)) ∧
      Function.Exact (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₁ D₁ hD₁ hP₁)) δ₁ ∧
      BoundaryRange (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁) hD₁
        (SupportDuality.restrictedExactInclusion D₁ P₁ hP₁) δ₁ ∧
      Function.Exact (nativeMapWittGroup (SupportDuality.restrictedExactInclusion D₂ P₂ hP₂))
        (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₂ D₂ hD₂ hP₂)) ∧
      Function.Exact (nativeMapWittGroup (Verdier.nativeQuotientFunctor P₂ D₂ hD₂ hP₂)) δ₂ ∧
      BoundaryRange (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂) hD₂
        (SupportDuality.restrictedExactInclusion D₂ P₂ hP₂) δ₂ ∧
      ∀ x, nativeMapWittGroup
        (neighborFunctor (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁)
          (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂)
          (restrictedExactFunctor P₁ P₂ D₁ hP₁ D₂ hP₂ F hF)) (δ₁ x) =
        δ₂ (nativeMapWittGroup (Verdier.nativeQuotientMap P₁ P₂ D₁ hD₁ hP₁ D₂ hD₂ hP₂ F hF) x) := by
  let I₁ := SupportDuality.restrictedExactInclusion D₁ P₁ hP₁
  let I₂ := SupportDuality.restrictedExactInclusion D₂ P₂ hP₂
  let π₁ := Verdier.nativeQuotientFunctor P₁ D₁ hD₁ hP₁
  let π₂ := Verdier.nativeQuotientFunctor P₂ D₂ hD₂ hP₂
  let Fr := restrictedExactFunctor P₁ P₂ D₁ hP₁ D₂ hP₂ F hF
  let Fq := Verdier.nativeQuotientMap P₁ P₂ D₁ hD₁ hP₁ D₂ hD₂ hP₂ F hF
  apply rows X₁ X₂ P₁.FullSubcategory C₁ P₁.trW.Localization
    P₂.FullSubcategory C₂ P₂.trW.Localization E₁ E₂
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (SupportDuality.restrictedDuality D₁ P₁ hP₁) D₁
    (Verdier.nativeQuotientDuality P₁ D₁ hD₁ hP₁)
    (SupportDuality.restrictedDuality D₂ P₂ hP₂) D₂
    (Verdier.nativeQuotientDuality P₂ D₂ hD₂ hP₂)
    (Verdier.coverRestricted_isExact D₁ hD₁ P₁ hP₁) hD₁
    (Verdier.nativeQuotientDuality_isExact P₁ D₁ hD₁ hP₁)
    (Verdier.coverRestricted_isExact D₂ hD₂ P₂ hP₂) hD₂
    (Verdier.nativeQuotientDuality_isExact P₂ D₂ hD₂ hP₂)
    I₁ π₁ I₂ π₂ Fr F Fq
  · exact inferInstanceAs P₁.ι.Full
  · exact inferInstanceAs P₁.ι.Faithful
  · exact inferInstanceAs P₂.ι.Full
  · exact inferInstanceAs P₂.ι.Faithful
  · rintro Y Z ⟨r⟩
    change P₁.ι.essImage Y
    rw [supportInclusion_essImage]
    exact P₁.prop_of_retract r Z.property
  · rintro Y Z ⟨r⟩
    change P₂.ι.essImage Y
    rw [supportInclusion_essImage]
    exact P₂.prop_of_retract r Z.property
  · change P₁.trW.Q.IsLocalization P₁.ι.essImage.trW
    rw [supportInclusion_essImage]
    infer_instance
  · change P₂.trW.Q.IsLocalization P₂.ι.essImage.trW
    rw [supportInclusion_essImage]
    infer_instance
  · let c := restrictedExactFunctorComparison P₁ P₂ D₁ hP₁ D₂ hP₂ F hF
    refine ⟨comparisonSymm c, ?_⟩
    letI := I₁.commShift
    letI := I₂.commShift
    letI := Fr.commShift
    letI := F.commShift
    letI : (Fr.toDualityFunctor.comp I₂.toDualityFunctor).functor.CommShift ℤ :=
      (composeExact Fr I₂).commShift
    letI : (I₁.toDualityFunctor.comp F.toDualityFunctor).functor.CommShift ℤ :=
      (composeExact I₁ F).commShift
    haveI : NatTrans.CommShift c.iso.hom ℤ :=
      restrictedExactFunctorComparison_shift P₁ P₂ D₁ hP₁ D₂ hP₂ F hF
    change NatTrans.CommShift c.iso.inv ℤ
    infer_instance
  · exact ⟨Verdier.nativeQuotientMapComparison P₁ P₂ D₁ hD₁ hP₁ D₂ hD₂ hP₂ F hF,
      Verdier.nativeQuotientMapComparison_shift P₁ P₂ D₁ hD₁ hP₁ D₂ hD₂ hP₂ F hF⟩

end Pair
end
end Submission.Obl.hs304_reduced_stage_chain
