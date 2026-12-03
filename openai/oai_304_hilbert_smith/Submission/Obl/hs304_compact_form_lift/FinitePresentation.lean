-- Adapted from this LOT tree, obligation o170, session x0623, commit 6b2fe45,
-- Submission/Obl/hs304_compact_witt_homotopy/FinitePresentation.lean.
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_form_lift

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

noncomputable section

universe v u w

section DirectedUnion

variable {C : Type u} [Category.{v} C] {ι : Type w}

/-- The union of a family of object properties, in explicit existential form. -/
def familyUnion (P : ι → ObjectProperty C) : ObjectProperty C := fun X => ∃ i, P i X

/-- Retracts use only the stage containing the object. -/
theorem familyUnion_retracts (P : ι → ObjectProperty C)
    [∀ i, (P i).IsStableUnderRetracts] : (familyUnion P).IsStableUnderRetracts where
  of_retract := by
    rintro X Y r ⟨i, hY⟩
    exact ⟨i, (P i).prop_of_retract r hY⟩

variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A directed union of thick triangulated object properties is thick and
triangulated. In particular, a finite construction takes place in one stage. -/
theorem familyUnion_triangulated [Nonempty ι] (P : ι → ObjectProperty C)
    [∀ i, (P i).IsStableUnderRetracts] [∀ i, (P i).IsTriangulated]
    (hdir : Directed (· ≤ ·) P) : (familyUnion P).IsTriangulated := by
  let := familyUnion_retracts P
  have : (familyUnion P).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨X, hX⟩ := ObjectProperty.exists_prop_of_nonempty (P i)
    exact ⟨X, i, hX⟩
  refine {
    toContainsZero := inferInstance
    isStableUnderShiftBy := fun n => ObjectProperty.IsStableUnderShiftBy.mk ?_
    toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' ?_ }
  · rintro X ⟨i, hX⟩
    exact ⟨i, (P i).le_shift n X hX⟩
  · rintro T hT ⟨i, h₁⟩ ⟨j, h₃⟩
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, (P k).ext_of_isTriangulatedClosed₂ T hT (hik _ h₁) (hjk _ h₃)⟩

end DirectedUnion

section CompactPresentation

open TopologicalSpace

local instance finitePresentationDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The fixed generators with the additional requirement that their entire
compact source image lie in the specified compact set. -/
def supportedGenerators (X : TopCat.{0}) (K : Compacts X) : ObjectProperty (Ambient X) :=
  fun A => A = 0 ∨ ∃ (N : ℕ)
    (S : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (_hS : S.faces.Finite) (f : C(↥S.space, X)),
    Set.range f ⊆ (K : Set X) ∧
      Nonempty (A ≅ (derivedPush (TopCat.ofHom f)).obj
        (realConstantComplex (TopCat.of ↥S.space)))

local instance supportedGeneratorsNonempty (X : TopCat.{0}) (K : Compacts X) :
    (supportedGenerators X K).Nonempty := ⟨0, Or.inl rfl⟩

/-- One compact set controls every generator in this thick presentation. -/
def compactPresentation (X : TopCat.{0}) (K : Compacts X) : ObjectProperty (Ambient X) :=
  (supportedGenerators X K).triangEnvelope

local instance compactPresentationRetracts (X : TopCat.{0}) (K : Compacts X) :
    (compactPresentation X K).IsStableUnderRetracts := by
  dsimp [compactPresentation]
  infer_instance

local instance compactPresentationTriangulated (X : TopCat.{0}) (K : Compacts X) :
    (compactPresentation X K).IsTriangulated := by
  dsimp [compactPresentation]
  infer_instance

theorem supportedGenerators_mono (X : TopCat.{0}) {K L : Compacts X} (h : K ≤ L) :
    supportedGenerators X K ≤ supportedGenerators X L := by
  rintro A (hA | ⟨N, S, hS, f, hf, e⟩)
  · exact Or.inl hA
  · exact Or.inr ⟨N, S, hS, f, hf.trans h, e⟩

theorem compactPresentation_mono (X : TopCat.{0}) {K L : Compacts X} (h : K ≤ L) :
    compactPresentation X K ≤ compactPresentation X L :=
  ObjectProperty.monotone_triangEnvelope (supportedGenerators_mono X h)

theorem compactPresentation_directed (X : TopCat.{0}) :
    Directed (· ≤ ·) (compactPresentation X) := by
  intro K L
  exact ⟨K ⊔ L, compactPresentation_mono X le_sup_left,
    compactPresentation_mono X le_sup_right⟩

/-- Each compact-source generator already has a compact bound on its
whole image; the bound does not come from a cohomological support argument. -/
theorem generators_le_compactPresentation_union (X : TopCat.{0}) :
    generators X ≤ familyUnion (compactPresentation X) := by
  rintro A (hA | ⟨N, S, hS, f, e⟩)
  · exact ⟨⊥, ObjectProperty.le_triangEnvelope _ A (Or.inl hA)⟩
  · have : CompactSpace ↥S.space := isCompact_iff_compactSpace.mp
      (Submission.Lib.HS304CompactSourceFunctors.polyhedron_isCompact N S hS)
    let K : Compacts X := ⟨Set.range f, isCompact_range f.continuous⟩
    exact ⟨K, ObjectProperty.le_triangEnvelope _ A
      (Or.inr ⟨N, S, hS, f, Set.Subset.rfl, e⟩)⟩

/-- Every fixed test object has one finite thick presentation whose source
images all lie in a common compact subset. This does not assert descent to
an arbitrary compact subset on which its cohomology happens to be supported. -/
theorem testObjects_compactPresentation (X : TopCat.{0}) (A : Ambient X)
    (hA : testObjects X A) : ∃ K : Compacts X, compactPresentation X K A := by
  let := familyUnion_retracts (compactPresentation X)
  let := familyUnion_triangulated (compactPresentation X) (compactPresentation_directed X)
  have h : (generators X).triangEnvelope ≤ familyUnion (compactPresentation X) :=
    (ObjectProperty.triangEnvelope_le_iff (generators X)).mpr
      (generators_le_compactPresentation_union X)
  exact h A hA

end CompactPresentation

end
end Submission.Obl.hs304_compact_form_lift
