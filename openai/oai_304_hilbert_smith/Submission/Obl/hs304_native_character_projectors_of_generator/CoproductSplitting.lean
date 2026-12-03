-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/CoproductSplitting.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/CoproductSplitting.lean.
import Submission.Lib.HS304SheafCharacters.CoproductDiagonal
import Mathlib.CategoryTheory.ObjectProperty.Retract

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Canonical split inclusions of arbitrary subsets of an algebraic coproduct. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.Character

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  {ι : Type*} (F : ι → C) [HasCoproduct F] (S : Set ι)
  [HasCoproduct (fun a : S => F a.1)]

/-- Include the summands indexed by a subset. -/
def coproductSubsetInclusion : (∐ fun a : S => F a.1) ⟶ ∐ F :=
  Sigma.desc (fun a : S => Sigma.ι F a.1)

/-- Retain the selected summands and kill all the others. -/
def coproductSubsetRetraction : (∐ F) ⟶ ∐ fun a : S => F a.1 :=
  Sigma.desc (fun a => if ha : a ∈ S then Sigma.ι (fun b : S => F b.1) ⟨a, ha⟩ else 0)

omit [Preadditive C] in
@[reassoc (attr := simp)]
theorem ι_coproductSubsetInclusion (a : S) :
    Sigma.ι (fun b : S => F b.1) a ≫ coproductSubsetInclusion F S = Sigma.ι F a.1 := by
  simp [coproductSubsetInclusion]

@[reassoc (attr := simp)]
theorem ι_coproductSubsetRetraction (a : ι) :
    Sigma.ι F a ≫ coproductSubsetRetraction F S =
      if ha : a ∈ S then Sigma.ι (fun b : S => F b.1) ⟨a, ha⟩ else 0 := by
  simp [coproductSubsetRetraction]

@[simp] theorem coproductSubsetInclusion_retraction :
    coproductSubsetInclusion F S ≫ coproductSubsetRetraction F S = 𝟙 _ := by
  apply Sigma.hom_ext
  intro a
  simp [a.2]

theorem coproductSubsetRetraction_inclusion :
    coproductSubsetRetraction F S ≫ coproductSubsetInclusion F S =
      coproductSubsetProjector (K := K) F S := by
  apply Sigma.hom_ext
  intro a
  by_cases ha : a ∈ S <;> simp [ha]

variable [HasCoproduct (fun a : (Sᶜ : Set ι) => F a.1)]

/-- The complementary subset supplies the literal complementary split projector. -/
theorem coproductSubset_complement :
    𝟙 (∐ F) - coproductSubsetRetraction F S ≫ coproductSubsetInclusion F S =
      coproductSubsetRetraction F Sᶜ ≫ coproductSubsetInclusion F Sᶜ := by
  apply Sigma.hom_ext
  intro a
  by_cases ha : a ∈ S <;> simp [Preadditive.comp_sub, ha]

section Transport

omit [HasCoproduct (fun a : (Sᶜ : Set ι) => F a.1)]

variable {B : Type*} [Category* B] (H : C ⥤ B) {Y : B} (e : H.obj (∐ F) ≅ Y)

/-- Applying any functor to the literal splitting gives an actual retract,
before a form or duality has been chosen on the target. -/
def mappedSubsetRetract : Retract (H.obj (∐ fun a : S => F a.1)) Y where
  i := H.map (coproductSubsetInclusion F S) ≫ e.hom
  r := e.inv ≫ H.map (coproductSubsetRetraction F S)
  retract := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← H.map_comp, coproductSubsetInclusion_retraction, H.map_id]

include e in
/-- Every retract-stable property of the modeled object holds on the
transported subset sum, independently of orthogonality. -/
theorem property_mappedSubset (P : ObjectProperty B) [P.IsStableUnderRetracts]
    (hY : P Y) : P (H.obj (∐ fun a : S => F a.1)) :=
  ObjectProperty.prop_of_retract P (mappedSubsetRetract F S H e) hY

end Transport

end
end Submission.Obl.hs304_native_character_projectors_of_generator.Character
