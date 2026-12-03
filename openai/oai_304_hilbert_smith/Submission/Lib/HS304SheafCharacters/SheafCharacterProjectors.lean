-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Submission.Lib.HS304SheafCharacters.CoproductDiagonal

/-!
# Actual projectors on the character-decomposed sheaf

The stalkwise character coproduct gives endomorphisms of the original
sheaf for every character subset. Their finite partition relations hold
as equalities of actual sheaf morphisms, ready for functorial transport.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
    {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} K) X) (T : F ⟶ F)
    (p : ℕ) (hp : 0 < p)
    (hT : ∀ (x : X) (v : (sheafStalk x).obj F),
      ∃ k : ℕ, (stalkEnd F T x ^ (p ^ k)) v = v)

@[reassoc (attr := simp)]
theorem ι_characterCoproductIso_hom (a : PowerRoot K p) :
    Sigma.ι (fun a : PowerRoot K p => eigenSheaf F T a.1) a ≫
      (characterCoproductIso F T p hp hT).hom = eigenSheafι F T a.1 := by
  change _ ≫ characterCoproductMap F T p = _
  simp [characterCoproductMap]

@[reassoc (attr := simp)]
theorem eigenSheafι_characterCoproductIso_inv (a : PowerRoot K p) :
    eigenSheafι F T a.1 ≫ (characterCoproductIso F T p hp hT).inv =
      Sigma.ι (fun a : PowerRoot K p => eigenSheaf F T a.1) a := by
  rw [← ι_characterCoproductIso_hom F T p hp hT a, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

include hp hT in
/-- Morphisms out of a locally periodic sheaf are determined on the character summands. -/
theorem sheaf_hom_ext_on_characters {G : TopCat.Sheaf (ModuleCat.{0} K) X}
    {f g : F ⟶ G}
    (h : ∀ a : PowerRoot K p, eigenSheafι F T a.1 ≫ f = eigenSheafι F T a.1 ≫ g) : f = g := by
  apply (cancel_epi (characterCoproductIso F T p hp hT).hom).mp
  apply Sigma.hom_ext
  intro a
  simpa only [Category.assoc, ι_characterCoproductIso_hom_assoc] using h a

/-- The canonical projector selecting an arbitrary character subset. -/
def sheafCharacterProjector (D : Set (PowerRoot K p)) : F ⟶ F :=
  (characterCoproductIso F T p hp hT).inv ≫
    coproductSubsetProjector (K := K) (fun a : PowerRoot K p => eigenSheaf F T a.1) D ≫
    (characterCoproductIso F T p hp hT).hom

@[reassoc (attr := simp)]
theorem eigenSheafι_sheafCharacterProjector (D : Set (PowerRoot K p)) (a : PowerRoot K p) :
    eigenSheafι F T a.1 ≫ sheafCharacterProjector F T p hp hT D =
      if a ∈ D then eigenSheafι F T a.1 else 0 := by
  simp only [sheafCharacterProjector, ← Category.assoc,
    eigenSheafι_characterCoproductIso_inv, ι_coproductSubsetProjector]
  split_ifs <;> simp

theorem sheafCharacterProjector_comp (D E : Set (PowerRoot K p)) :
    sheafCharacterProjector F T p hp hT D ≫ sheafCharacterProjector F T p hp hT E =
      sheafCharacterProjector F T p hp hT (D ∩ E) := by
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  by_cases hD : a ∈ D <;> by_cases hE : a ∈ E <;> simp [hD, hE]

theorem sheafCharacterProjector_idempotent (D : Set (PowerRoot K p)) :
    sheafCharacterProjector F T p hp hT D ≫ sheafCharacterProjector F T p hp hT D =
      sheafCharacterProjector F T p hp hT D := by
  rw [sheafCharacterProjector_comp, Set.inter_self]

theorem sheafCharacterProjector_disjoint (D E : Set (PowerRoot K p)) (h : Disjoint D E) :
    sheafCharacterProjector F T p hp hT D ≫ sheafCharacterProjector F T p hp hT E = 0 := by
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  by_cases hD : a ∈ D
  · have hE : a ∉ E := fun ha => Set.disjoint_left.mp h hD ha
    simp [hD, hE]
  · simp [hD]

/-- Projectors for a finite character partition add to the identity. -/
theorem sum_sheafCharacterProjector {ι : Type*} [Fintype ι]
    (D : ι → Set (PowerRoot K p)) (hD : ∀ a, ∃! i, a ∈ D i) :
    (∑ i, sheafCharacterProjector F T p hp hT (D i)) = 𝟙 F := by
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  obtain ⟨i, hi, hi'⟩ := hD a
  simp only [Preadditive.comp_sum, eigenSheafι_sheafCharacterProjector, Category.comp_id]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    rw [ite_eq_right (fun hj => hji (hi' j hj))]
  · simp

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
/-- An intertwiner induces a morphism on the kernel eigensheaves. -/
def eigenSheafMap {G : TopCat.Sheaf (ModuleCat.{0} K) X} (U : G ⟶ G)
    (f : F ⟶ G) (hf : T ≫ f = f ≫ U) (a : K) :
    eigenSheaf F T a ⟶ eigenSheaf G U a :=
  kernel.map (T - a • 𝟙 F) (U - a • 𝟙 G) f f
    (by simpa using congrArg (fun u => u - a • f) hf)

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
@[reassoc (attr := simp)]
theorem eigenSheafMap_ι {G : TopCat.Sheaf (ModuleCat.{0} K) X} (U : G ⟶ G)
    (f : F ⟶ G) (hf : T ≫ f = f ≫ U) (a : K) :
    eigenSheafMap F T U f hf a ≫ eigenSheafι G U a = eigenSheafι F T a ≫ f := by
  exact kernel.lift_ι _ _ _

/-- Character projectors commute with all intertwining sheaf morphisms. -/
theorem sheafCharacterProjector_natural {G : TopCat.Sheaf (ModuleCat.{0} K) X}
    (U : G ⟶ G)
    (hU : ∀ (x : X) (v : (sheafStalk x).obj G),
      ∃ k : ℕ, (stalkEnd G U x ^ (p ^ k)) v = v)
    (f : F ⟶ G) (hf : T ≫ f = f ≫ U) (D : Set (PowerRoot K p)) :
    sheafCharacterProjector F T p hp hT D ≫ f =
      f ≫ sheafCharacterProjector G U p hp hU D := by
  apply sheaf_hom_ext_on_characters F T p hp hT
  intro a
  rw [← Category.assoc, eigenSheafι_sheafCharacterProjector,
    ← eigenSheafMap_ι_assoc F T U f hf a.1,
    eigenSheafι_sheafCharacterProjector]
  split_ifs <;> simp

/-- A character subsum is an actual algebraic sheaf coproduct. -/
abbrev characterSubsum (D : Set (PowerRoot K p)) : TopCat.Sheaf (ModuleCat.{0} K) X :=
  ∐ fun a : D => eigenSheaf F T a.1.1

/-- Off the excluded character, the inverse-generator minus its scalar
has an inverse defined separately on every character summand. -/
def characterSubsumResolventIso (D : Set (PowerRoot K p)) (a : PowerRoot K p) (ha : a ∉ D) :
    characterSubsum F T p D ≅ characterSubsum F T p D :=
  coproductDiagonalIso (fun b : D => eigenSheaf F T b.1.1)
    (fun b => b.1.1⁻¹ - a.1⁻¹) (by
      intro b hb
      have hba : b.1 = a := Subtype.ext (inv_injective (sub_eq_zero.mp hb))
      exact ha (hba ▸ b.2))

end

end Submission.Lib.HS304SheafCharacters
