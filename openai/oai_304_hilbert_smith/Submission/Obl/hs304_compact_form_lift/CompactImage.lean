-- Adapted from this LOT tree, obligation o170, session x0623, commit 6b2fe45,
-- Submission/Obl/hs304_compact_witt_homotopy/CompactImage.lean.
import Submission.Obl.hs304_compact_form_lift.FinitePresentation
import Submission.Obl.hs304_compact_form_lift.CompactSubspace
import Submission.Obl.hs304_compact_form_lift.ThickImage
import Submission.Lib.HS304DerivedSheaves.SheafAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compact_form_lift

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped ZeroObject Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance compactImageDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance compactImageTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance compactImageTestRetracts (X : TopCat.{0}) :
    (testObjects X).IsStableUnderRetracts := by dsimp [testObjects]; infer_instance

/-- A compact-source map whose image is contained in K factors through
its literal compact subspace. -/
def factorToCompact (X : TestSpace) (K : Compacts X.top) {Z : Type} [TopologicalSpace Z]
    (f : C(Z, X.top)) (hf : Set.range f ⊆ (K : Set X.top)) :
    C(Z, (compactSubspace X K).top) :=
  ⟨fun z => ⟨f z, hf (Set.mem_range_self z)⟩, f.continuous.subtype_mk _⟩

/-- The image of the fixed test property on K under the actual derived
closed-subspace direct image. -/
def compactImage (X : TestSpace) (K : Compacts X.top) : ObjectProperty (Ambient X.top) :=
  (testObjects (compactSubspace X K).top).map
    (derivedPushforward (R := ℝ) (TopCat.ofHom (compactInclusion X K)))

/-- Every generator in the bounded presentation has an actual source object
in TestCategory K, by factoring its source map. -/
theorem supportedGenerators_compactImage (X : TestSpace) (K : Compacts X.top) :
    supportedGenerators X.top K ≤ compactImage X K := by
  rintro A (rfl | ⟨N, S, hS, f, hf, ⟨e⟩⟩)
  · exact ⟨0, (testObjects (compactSubspace X K).top).prop_zero,
      ⟨(derivedPushforward (R := ℝ)
        (TopCat.ofHom (compactInclusion X K))).mapZeroObject⟩⟩
  · let fK := factorToCompact X K f hf
    let B : Ambient (compactSubspace X K).top :=
      (derivedPush (TopCat.ofHom fK)).obj (realConstantComplex (TopCat.of ↥S.space))
    have hB : testObjects (compactSubspace X K).top B := by
      apply (generators (compactSubspace X K).top).le_triangEnvelope
      exact Or.inr ⟨N, S, hS, fK, ⟨Iso.refl _⟩⟩
    refine ⟨B, hB, ⟨?_⟩⟩
    exact (derivedPushforwardCompIso ℝ (TopCat.ofHom fK)
      (TopCat.ofHom (compactInclusion X K))).symm.app _ ≪≫ e.symm

/-- Fully faithful closed derived direct image lifts the entire finite
thick presentation, including its retracts. -/
theorem compactPresentation_compactImage (X : TestSpace) (K : Compacts X.top)
    (hF : (derivedPushforward (R := ℝ)
      (TopCat.ofHom (compactInclusion X K))).FullyFaithful) :
    compactPresentation X.top K ≤ compactImage X K := by
  let F := derivedPushforward (R := ℝ) (TopCat.ofHom (compactInclusion X K))
  let : F.Full := hF.full
  let : F.Faithful := hF.faithful
  let : (compactImage X K).IsStableUnderRetracts :=
    rightAdjoint_image_retracts (testObjects (compactSubspace X K).top)
      (derivedPullback (R := ℝ) (TopCat.ofHom (compactInclusion X K))) F
      (derivedPullbackPushforwardAdjunction (R := ℝ) (TopCat.ofHom (compactInclusion X K)))
  have : (compactImage X K).IsTriangulated := by
    change ((testObjects (compactSubspace X K).top).map F).IsTriangulated
    infer_instance
  exact (ObjectProperty.triangEnvelope_le_iff (supportedGenerators X.top K)).mpr
    (supportedGenerators_compactImage X K)

/-- Conditional only on the independent fully-faithful-derived-embedding
API: every actual test object is a closed compact image of a test object. -/
theorem testObject_compactImage (X : TestSpace) (A : TestCategory X.top)
    (hF : ∀ K : Compacts X.top, (derivedPushforward (R := ℝ)
      (TopCat.ofHom (compactInclusion X K))).FullyFaithful) :
    ∃ K : Compacts X.top, compactImage X K A.obj := by
  obtain ⟨K, hK⟩ := testObjects_compactPresentation X.top A.obj A.property
  exact ⟨K, compactPresentation_compactImage X K (hF K) A.obj hK⟩

end
end Submission.Obl.hs304_compact_form_lift
