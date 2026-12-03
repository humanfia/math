-- Adapted from this LOT tree, o242 (hs304_translated_pole_localization_data), branch x1196
-- at e6f20f1f, file SectionNormalization.lean; only the namespace and module paths are changed.
-- Credits of that file, if any, follow.
import Submission.Obl.hs304_translated_region_contraction.Degree.DegreeNeighbor
import Submission.Obl.hs304_open_core_image_duality.SupportDuality
import Submission.Obl.hs304_compactification_image_descent.FaithfulImage

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_translated_region_contraction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality
open Submission.Obl.hs304_compactification_image_descent

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {B : Type u₂} [Category.{v₂} B] [HasShift B ℤ] [Preadditive B]
    [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
    {D : Duality C} {E : Duality B}

/-- A section with a projection-normalized pairing, retaining the actual
carrier functor up to a specified natural isomorphism. -/
structure ExactSectionNormalization (S : ExactDualityFunctor D E)
    (P : ExactDualityFunctor E D) where
  sectionFunctor : ExactDualityFunctor D E
  underlying : sectionFunctor.functor ≅ S.functor
  identity : (sectionFunctor.toDualityFunctor.comp P.toDualityFunctor).IdentityComparison

/-- Normalize the section through its full image, where the projection is
fully faithful. The original carrier counit need not respect the originally
chosen exact shifts; the reflected shifts are used for the new section. -/
def normalizeExactSection (S : ExactDualityFunctor D E) (P : ExactDualityFunctor E D)
    (hS : S.functor.FullyFaithful) (κ : S.functor ⋙ P.functor ≅ 𝟭 C) :
    ExactSectionNormalization S P := by
  letI := hS.full
  letI := hS.faithful
  letI := S.commShift
  letI : S.functor.IsTriangulated := ⟨S.distinguished⟩
  let Q := S.functor.essImage
  have hQ : ∀ X, Q X → Q (E.obj X) := fun _ hX => essImage_dual S.toDualityFunctor hX
  let J := SupportDuality.restrictedExactInclusion E Q hQ
  let K := Submission.Obl.hs304_compact_support_image_duality.composeExact J P
  have hSP : (S.functor ⋙ P.functor).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful (𝟭 C)).ofIso κ.symm
  have hK : K.functor.FullyFaithful := by
    apply Classical.choice
    apply (Functor.FullyFaithful.nonempty_iff_map_bijective K.functor).mpr
    intro X Y
    exact (map_bijective_on_essImage S.functor P.functor hS hSP
      X.property Y.property).comp (Q.fullyFaithfulι.map_bijective X Y)
  let a : S.functor.toEssImage ⋙ K.functor ≅ 𝟭 C :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight S.functor.toEssImageCompι P.functor ≪≫ κ
  let H := Submission.Obl.hs304_compact_support_image_duality.reflectExact K hK
    S.functor.toEssImage (identityNativeExact D) a
  let c := Submission.Obl.hs304_compact_support_image_duality.reflectDualityFunctorComparison
    K.toDualityFunctor hK S.functor.toEssImage (identityNativeExact D).toDualityFunctor a
  exact
    { sectionFunctor := Submission.Obl.hs304_compact_support_image_duality.composeExact H J
      underlying := S.functor.toEssImageCompι
      identity := identityComparisonOfIso (comparisonTrans
        (comparisonAssociator H.toDualityFunctor J.toDualityFunctor P.toDualityFunctor) c) }

/-- A normalized section agrees with any original section whose projection
already has a pairing-compatible identity comparison. -/
def ExactSectionNormalization.compatibleOriginal
    (S : ExactDualityFunctor D E) (P : ExactDualityFunctor E D)
    (hS : S.functor.FullyFaithful) (κ : S.functor ⋙ P.functor ≅ 𝟭 C)
    (N : ExactSectionNormalization S P)
    (ψ : (S.toDualityFunctor.comp P.toDualityFunctor).IdentityComparison) :
    N.sectionFunctor.toDualityFunctor.CompatibleIso S.toDualityFunctor := by
  have hSP : (S.functor ⋙ P.functor).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful (𝟭 C)).ofIso κ.symm
  exact liftCompatibleIsoOnImage S.toDualityFunctor P.toDualityFunctor hS hSP
    N.sectionFunctor.toDualityFunctor S.toDualityFunctor
    (fun X => ⟨X, ⟨(N.underlying.app X).symm⟩⟩)
    (fun X => ⟨X, ⟨Iso.refl _⟩⟩)
    (comparisonTrans (identityComparisonAsIso N.identity)
      (comparisonSymm (identityComparisonAsIso ψ)))

/-- Endpoint projection identities can be chosen in every translated degree
without a shift-compatibility assumption on the original geometric counit. -/
def normalizedDegreeSection (D : ExactDualityData C) (E : ExactDualityData B)
    (S : ExactDualityFunctor D.duality E.duality)
    (P : ExactDualityFunctor E.duality D.duality)
    (hS : S.functor.FullyFaithful) (κ : S.functor ⋙ P.functor ≅ 𝟭 C) (r : ℤ) :
    ExactSectionNormalization (ExactDualityData.degreeFunctor D E S r)
      (ExactDualityData.degreeFunctor E D P r) := by
  apply normalizeExactSection
  · simpa only [ExactDualityData.degreeFunctor_underlying] using hS
  · simpa only [ExactDualityData.degreeFunctor_underlying] using κ

end

end Submission.Obl.hs304_translated_region_contraction
