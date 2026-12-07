-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/SheafCharacterResolvents.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/SheafCharacterResolvents.lean.
import Submission.Lib.HS304SheafCharacters.SheafCharacterProjectors
import Submission.Obl.hs304_native_character_projectors_of_generator.CoproductSplitting

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! The inverse generator and its actual invertible resolvent on a character
subsum. These are ordinary sheaf morphisms, so any additive functor transports
the identities, including a derived direct-image functor. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.Character

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open CategoryTheory CategoryTheory.Limits
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.Character
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
  {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} K) X) (T : F ⟶ F)
  (p : ℕ) (hp : 0 < p)
  (hT : ∀ (x : X) (v : (sheafStalk x).obj F),
    ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v)

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
include hp in
/-- Every root in this character index is invertible. -/
theorem powerRoot_ne_zero (a : PowerRoot K p) : a.1 ≠ 0 := by
  obtain ⟨k, hk⟩ := a.2
  intro ha
  rw [ha, zero_pow (pow_pos hp k).ne'] at hk
  exact zero_ne_one hk

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
/-- Multiplication by a nonzero character scalar is an actual sheaf isomorphism. -/
def sheafScalarIso (a : PowerRoot K p) : F ≅ F where
  hom := a.1 • 𝟙 F
  inv := a.1⁻¹ • 𝟙 F
  hom_inv_id := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, inv_mul_cancel₀ (powerRoot_ne_zero p hp a), one_smul]
  inv_hom_id := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul, mul_inv_cancel₀ (powerRoot_ne_zero p hp a), one_smul]

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
@[reassoc (attr := simp)]
theorem eigenSheafι_generator (a : K) :
    eigenSheafι F T a ≫ T = a • eigenSheafι F T a := by
  have h := kernel.condition (T - a • 𝟙 F)
  change eigenSheafι F T a ≫ (T - a • 𝟙 F) = 0 at h
  simpa only [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, sub_eq_zero] using h

/-- The locally periodic generator is an actual isomorphism. -/
def sheafGeneratorIso : F ≅ F :=
  (characterCoproductIso F T p hp hT).symm ≪≫
    coproductDiagonalIso (fun a : PowerRoot K p => eigenSheaf F T a.1)
      (fun a => a.1) (powerRoot_ne_zero p hp) ≪≫
    characterCoproductIso F T p hp hT

@[simp] theorem sheafGeneratorIso_hom : (sheafGeneratorIso F T p hp hT).hom = T := by
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  simp [sheafGeneratorIso, coproductDiagonalIso]

@[reassoc (attr := simp)]
theorem eigenSheafι_generator_inv (a : PowerRoot K p) :
    eigenSheafι F T a.1 ≫ (sheafGeneratorIso F T p hp hT).inv =
      a.1⁻¹ • eigenSheafι F T a.1 := by
  apply (cancel_mono (sheafGeneratorIso F T p hp hT).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
    sheafGeneratorIso_hom, eigenSheafι_generator, smul_smul,
    inv_mul_cancel₀ (powerRoot_ne_zero p hp a), one_smul]

/-- The actual inclusion of a character subsum into the original sheaf. -/
def characterSubsumι (S : Set (PowerRoot K p)) : characterSubsum F T p S ⟶ F :=
  coproductSubsetInclusion (fun a : PowerRoot K p => eigenSheaf F T a.1) S ≫
    (characterCoproductIso F T p hp hT).hom

/-- Its canonical split retraction. -/
def characterSubsumRetraction (S : Set (PowerRoot K p)) : F ⟶ characterSubsum F T p S :=
  (characterCoproductIso F T p hp hT).inv ≫
    coproductSubsetRetraction (fun a : PowerRoot K p => eigenSheaf F T a.1) S

@[reassoc (attr := simp)]
theorem ι_characterSubsumι (S : Set (PowerRoot K p)) (a : S) :
    Sigma.ι (fun b : S => eigenSheaf F T b.1.1) a ≫ characterSubsumι F T p hp hT S =
      eigenSheafι F T a.1.1 := by
  change Sigma.ι (fun b : S => eigenSheaf F T b.1.1) a ≫
    (coproductSubsetInclusion (fun b : PowerRoot K p => eigenSheaf F T b.1) S ≫
      (characterCoproductIso F T p hp hT).hom) = _
  rw [← Category.assoc,
    ι_coproductSubsetInclusion (fun b : PowerRoot K p => eigenSheaf F T b.1) S a,
    ι_characterCoproductIso_hom]

@[simp] theorem characterSubsumι_retraction (S : Set (PowerRoot K p)) :
    characterSubsumι F T p hp hT S ≫ characterSubsumRetraction F T p hp hT S = 𝟙 _ := by
  simp only [characterSubsumι, characterSubsumRetraction, Category.assoc,
    Iso.hom_inv_id_assoc, coproductSubsetInclusion_retraction]

theorem characterSubsumRetraction_ι (S : Set (PowerRoot K p)) :
    characterSubsumRetraction F T p hp hT S ≫ characterSubsumι F T p hp hT S =
      sheafCharacterProjector F T p hp hT S := by
  simp only [characterSubsumι, characterSubsumRetraction, sheafCharacterProjector,
    Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun z => (characterCoproductIso F T p hp hT).inv ≫ z ≫
      (characterCoproductIso F T p hp hT).hom)
    (coproductSubsetRetraction_inclusion (K := K)
      (fun a : PowerRoot K p => eigenSheaf F T a.1) S)

/-- The literal complementary projector, before taking any quotient. -/
theorem characterSubsum_complement (S : Set (PowerRoot K p)) :
    𝟙 F - characterSubsumRetraction F T p hp hT S ≫ characterSubsumι F T p hp hT S =
      characterSubsumRetraction F T p hp hT Sᶜ ≫ characterSubsumι F T p hp hT Sᶜ := by
  simp only [characterSubsumRetraction_ι]
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  by_cases ha : a ∈ S <;> simp [Preadditive.comp_sub, ha]

/-- The inverse-generator resolvent on the excluded-character complement is
exactly the invertible diagonal already constructed on that subsum. -/
theorem characterSubsum_resolvent (S : Set (PowerRoot K p)) (a : PowerRoot K p) (ha : a ∉ S) :
    characterSubsumι F T p hp hT S ≫ ((sheafGeneratorIso F T p hp hT).inv - a.1⁻¹ • 𝟙 F) =
      (characterSubsumResolventIso F T p S a ha).hom ≫ characterSubsumι F T p hp hT S := by
  apply Sigma.hom_ext
  intro b
  simp [Preadditive.comp_sub, characterSubsumResolventIso, coproductDiagonalIso,
    sub_smul]

end
end Submission.Obl.hs304_native_character_projectors_of_generator.Character
