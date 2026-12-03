-- Adapted from this LOT tree, o192, session x0685, commit 21d23419,
-- Submission/Obl/hs304_semialgebraic_sheet_signature/ClopenForms.lean; renamed into the ancestor obligation namespace.
import Submission.Lib.HS304SheafWitt

/-!
# Orthogonal splitting of forms along a two-piece decomposition

Abstract form algebra for a category with duality that splits into two pieces:
duality-preserving restrictions `R₁, R₂` to the pieces, duality-preserving
images `P₁, P₂` from the pieces, the restriction of each image to its own piece
identified with the identity (compatibly with the dualities), vanishing cross
restrictions, and joint full faithfulness of the two restrictions. Every form
is then the orthogonal sum of the images of its two restrictions.

This is the formal part of the splitting of actual local forms over a clopen
partition; the geometric inputs (base change and the derived-sheaf joint full
faithfulness) are supplied elsewhere.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

universe v u v₁ u₁ v₂ u₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [HasShift C₂ ℤ]

/-- Mapping a form along a composite is mapping it along each factor in turn. -/
theorem comp_mapForm {C₃ : Type*} [Category* C₃] [Preadditive C₃] [HasShift C₃ ℤ]
    {D : Duality C} {D₁ : Duality C₁} {D₃ : Duality C₃}
    (F : DualityFunctor D D₁) (G : DualityFunctor D₁ D₃) (A : D.Form) :
    (F.comp G).mapForm A = G.mapForm (F.mapForm A) := by
  cases A with
  | mk obj pairing symmetric =>
    have hp : ((F.comp G).mapForm ⟨obj, pairing, symmetric⟩).pairing =
        (G.mapForm (F.mapForm ⟨obj, pairing, symmetric⟩)).pairing := by
      apply Iso.ext
      change G.functor.map (F.functor.map pairing.hom) ≫
          (G.functor.map (F.compare obj).hom ≫ (G.compare (F.functor.obj obj)).hom) =
        G.functor.map (F.functor.map pairing.hom ≫ (F.compare obj).hom) ≫
          (G.compare (F.functor.obj obj)).hom
      rw [Functor.map_comp, Category.assoc]
    change Duality.Form.mk _ _ _ = Duality.Form.mk _ _ _
    congr 1

/-- A two-piece splitting of a category with duality. -/
structure ClopenSplitting (D : Duality C) (D₁ : Duality C₁) (D₂ : Duality C₂) where
  /-- Restriction to the first piece. -/
  R₁ : DualityFunctor D D₁
  /-- Restriction to the second piece. -/
  R₂ : DualityFunctor D D₂
  /-- Image from the first piece. -/
  P₁ : DualityFunctor D₁ D
  /-- Image from the second piece. -/
  P₂ : DualityFunctor D₂ D
  R₁_additive : R₁.functor.Additive
  R₂_additive : R₂.functor.Additive
  /-- Restricting the first image to the first piece is the identity. -/
  self₁ : (P₁.comp R₁).IdentityComparison
  /-- Restricting the second image to the second piece is the identity. -/
  self₂ : (P₂.comp R₂).IdentityComparison
  /-- The first image restricts to zero on the second piece. -/
  cross₁₂ : ∀ X : C₁, IsZero (R₂.functor.obj (P₁.functor.obj X))
  /-- The second image restricts to zero on the first piece. -/
  cross₂₁ : ∀ X : C₂, IsZero (R₁.functor.obj (P₂.functor.obj X))
  /-- The two restrictions are jointly faithful. -/
  faithful : ∀ {A A' : C} (f g : A ⟶ A'), R₁.functor.map f = R₁.functor.map g →
    R₂.functor.map f = R₂.functor.map g → f = g
  /-- The two restrictions are jointly full. -/
  full : ∀ {A A' : C} (a₁ : R₁.functor.obj A ⟶ R₁.functor.obj A')
    (a₂ : R₂.functor.obj A ⟶ R₂.functor.obj A'),
    ∃ f : A ⟶ A', R₁.functor.map f = a₁ ∧ R₂.functor.map f = a₂

namespace ClopenSplitting

variable {D : Duality C} {D₁ : Duality C₁} {D₂ : Duality C₂}
  (S : ClopenSplitting D D₁ D₂)

/-- The image of the restriction to the first piece. -/
abbrev piece₁ (E : C) : C := S.P₁.functor.obj (S.R₁.functor.obj E)

/-- The image of the restriction to the second piece. -/
abbrev piece₂ (E : C) : C := S.P₂.functor.obj (S.R₂.functor.obj E)

/-- The canonical identification on the first piece. -/
abbrev θ₁ (E : C) : S.R₁.functor.obj (S.piece₁ E) ≅ S.R₁.functor.obj E :=
  S.self₁.iso.app (S.R₁.functor.obj E)

/-- The canonical identification on the second piece. -/
abbrev θ₂ (E : C) : S.R₂.functor.obj (S.piece₂ E) ≅ S.R₂.functor.obj E :=
  S.self₂.iso.app (S.R₂.functor.obj E)

/-- The projection to the first piece, defined by its two restrictions. -/
noncomputable def toPiece₁ (E : C) : E ⟶ S.piece₁ E :=
  (S.full (S.θ₁ E).inv 0).choose

/-- The projection to the second piece, defined by its two restrictions. -/
noncomputable def toPiece₂ (E : C) : E ⟶ S.piece₂ E :=
  (S.full 0 (S.θ₂ E).inv).choose

/-- The inclusion of the first piece. -/
noncomputable def ofPiece₁ (E : C) : S.piece₁ E ⟶ E :=
  (S.full (S.θ₁ E).hom 0).choose

/-- The inclusion of the second piece. -/
noncomputable def ofPiece₂ (E : C) : S.piece₂ E ⟶ E :=
  (S.full 0 (S.θ₂ E).hom).choose

@[simp] theorem R₁_toPiece₁ (E : C) : S.R₁.functor.map (S.toPiece₁ E) = (S.θ₁ E).inv :=
  (S.full (S.θ₁ E).inv 0).choose_spec.1

@[simp] theorem R₂_toPiece₁ (E : C) : S.R₂.functor.map (S.toPiece₁ E) = 0 :=
  (S.full (S.θ₁ E).inv 0).choose_spec.2

@[simp] theorem R₁_toPiece₂ (E : C) : S.R₁.functor.map (S.toPiece₂ E) = 0 :=
  (S.full 0 (S.θ₂ E).inv).choose_spec.1

@[simp] theorem R₂_toPiece₂ (E : C) : S.R₂.functor.map (S.toPiece₂ E) = (S.θ₂ E).inv :=
  (S.full 0 (S.θ₂ E).inv).choose_spec.2

@[simp] theorem R₁_ofPiece₁ (E : C) : S.R₁.functor.map (S.ofPiece₁ E) = (S.θ₁ E).hom :=
  (S.full (S.θ₁ E).hom 0).choose_spec.1

@[simp] theorem R₂_ofPiece₁ (E : C) : S.R₂.functor.map (S.ofPiece₁ E) = 0 :=
  (S.full (S.θ₁ E).hom 0).choose_spec.2

@[simp] theorem R₁_ofPiece₂ (E : C) : S.R₁.functor.map (S.ofPiece₂ E) = 0 :=
  (S.full 0 (S.θ₂ E).hom).choose_spec.1

@[simp] theorem R₂_ofPiece₂ (E : C) : S.R₂.functor.map (S.ofPiece₂ E) = (S.θ₂ E).hom :=
  (S.full 0 (S.θ₂ E).hom).choose_spec.2

/-- Joint faithfulness, read as an extensionality principle. -/
theorem ext {A A' : C} {f g : A ⟶ A'} (h₁ : S.R₁.functor.map f = S.R₁.functor.map g)
    (h₂ : S.R₂.functor.map f = S.R₂.functor.map g) : f = g :=
  S.faithful f g h₁ h₂

theorem R₁_map_zero (A A' : C) : S.R₁.functor.map (0 : A ⟶ A') = 0 := by
  have := S.R₁_additive
  exact Functor.map_zero _ _ _

theorem R₂_map_zero (A A' : C) : S.R₂.functor.map (0 : A ⟶ A') = 0 := by
  have := S.R₂_additive
  exact Functor.map_zero _ _ _

theorem R₁_map_add {A A' : C} (f g : A ⟶ A') :
    S.R₁.functor.map (f + g) = S.R₁.functor.map f + S.R₁.functor.map g := by
  have := S.R₁_additive
  exact Functor.map_add _

theorem R₂_map_add {A A' : C} (f g : A ⟶ A') :
    S.R₂.functor.map (f + g) = S.R₂.functor.map f + S.R₂.functor.map g := by
  have := S.R₂_additive
  exact Functor.map_add _

theorem toPiece₁_ofPiece₁ (E : C) : S.ofPiece₁ E ≫ S.toPiece₁ E = 𝟙 _ := by
  apply S.ext
  · rw [Functor.map_comp, R₁_ofPiece₁, R₁_toPiece₁, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · exact (S.cross₁₂ _).eq_of_src _ _

theorem toPiece₂_ofPiece₂ (E : C) : S.ofPiece₂ E ≫ S.toPiece₂ E = 𝟙 _ := by
  apply S.ext
  · exact (S.cross₂₁ _).eq_of_src _ _
  · rw [Functor.map_comp, R₂_ofPiece₂, R₂_toPiece₂, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

theorem ofPiece₁_toPiece₂ (E : C) : S.ofPiece₁ E ≫ S.toPiece₂ E = 0 := by
  apply S.ext
  · rw [Functor.map_comp, R₁_toPiece₂, Limits.comp_zero, R₁_map_zero]
  · rw [Functor.map_comp, R₂_ofPiece₁, Limits.zero_comp, R₂_map_zero]

theorem ofPiece₂_toPiece₁ (E : C) : S.ofPiece₂ E ≫ S.toPiece₁ E = 0 := by
  apply S.ext
  · rw [Functor.map_comp, R₁_ofPiece₂, Limits.zero_comp, R₁_map_zero]
  · rw [Functor.map_comp, R₂_toPiece₁, Limits.comp_zero, R₂_map_zero]

theorem pieces_sum (E : C) :
    S.toPiece₁ E ≫ S.ofPiece₁ E + S.toPiece₂ E ≫ S.ofPiece₂ E = 𝟙 E := by
  apply S.ext
  · rw [R₁_map_add, Functor.map_comp, Functor.map_comp, R₁_toPiece₁, R₁_ofPiece₁,
      R₁_toPiece₂, Limits.zero_comp, add_zero, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  · rw [R₂_map_add, Functor.map_comp, Functor.map_comp, R₂_toPiece₁, R₂_ofPiece₂,
      R₂_toPiece₂, Limits.zero_comp, zero_add, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The identification of the restricted first image, with explicit types. -/
def ι₁ (X : C₁) : S.R₁.functor.obj (S.P₁.functor.obj X) ≅ X := S.self₁.iso.app X

theorem ι₁_naturality {X Y : C₁} (g : X ⟶ Y) :
    S.R₁.functor.map (S.P₁.functor.map g) ≫ (S.ι₁ Y).hom = (S.ι₁ X).hom ≫ g :=
  S.self₁.iso.hom.naturality g

theorem ι₁_coherent (X : C₁) :
    S.R₁.functor.map (S.P₁.compare X).hom ≫ (S.R₁.compare (S.P₁.functor.obj X)).hom =
      (S.ι₁ (D₁.obj X)).hom ≫ D₁.map (S.ι₁ X).hom :=
  (S.self₁.coherent X).symm

theorem θ₁_eq (E : C) : S.θ₁ E = S.ι₁ (S.R₁.functor.obj E) := rfl

theorem R₁_toPiece₂_comp {E : C} {Z : C} (g : S.piece₂ E ⟶ Z) :
    S.R₁.functor.map (S.toPiece₂ E ≫ g) = 0 := by
  rw [Functor.map_comp, R₁_toPiece₂, Limits.zero_comp]

theorem R₂_toPiece₁_comp {E : C} {Z : C} (g : S.piece₁ E ⟶ Z) :
    S.R₂.functor.map (S.toPiece₁ E ≫ g) = 0 := by
  rw [Functor.map_comp, R₂_toPiece₁, Limits.zero_comp]

variable [HasBinaryBiproducts C]

/-- Every object is the biproduct of the images of its two restrictions. -/
@[simps] noncomputable def splitIso (E : C) : E ≅ S.piece₁ E ⊞ S.piece₂ E where
  hom := biprod.lift (S.toPiece₁ E) (S.toPiece₂ E)
  inv := biprod.desc (S.ofPiece₁ E) (S.ofPiece₂ E)
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact S.pieces_sum E
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [toPiece₁_ofPiece₁]
      · simp [ofPiece₁_toPiece₂]
    · apply biprod.hom_ext
      · simp [ofPiece₂_toPiece₁]
      · simp [toPiece₂_ofPiece₂]

/-- The core computation on the first piece, for an explicit restricted pairing. -/
theorem R₁_pairing_core (E : C) (q₁ : S.R₁.functor.obj E ⟶ D₁.obj (S.R₁.functor.obj E))
    (f : E ⟶ S.piece₁ E) (hf : S.R₁.functor.map f = (S.θ₁ E).inv) :
    S.R₁.functor.map f ≫
      S.R₁.functor.map (S.P₁.functor.map q₁ ≫ (S.P₁.compare (S.R₁.functor.obj E)).hom) ≫
        S.R₁.functor.map (D.map f) ≫ (S.R₁.compare E).hom = q₁ := by
  have hdual : D₁.map (S.ι₁ (S.R₁.functor.obj E)).hom ≫
      D₁.map (S.ι₁ (S.R₁.functor.obj E)).inv = 𝟙 _ := by
    rw [← Duality.map_comp, Iso.inv_hom_id, Duality.map_id]
  rw [θ₁_eq] at hf
  rw [Functor.map_comp]
  simp only [Category.assoc]
  rw [S.R₁.naturality f, hf, reassoc_of% (S.ι₁_coherent (S.R₁.functor.obj E)),
    reassoc_of% (S.ι₁_naturality q₁), hdual, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The core computation, as an equality of restricted morphisms. -/
theorem R₁_pairing_of (E : C) (q : E ⟶ D.obj E) (f : E ⟶ S.piece₁ E)
    (hf : S.R₁.functor.map f = (S.θ₁ E).inv) :
    S.R₁.functor.map (f ≫ (S.P₁.functor.map (S.R₁.functor.map q ≫ (S.R₁.compare E).hom) ≫
      (S.P₁.compare (S.R₁.functor.obj E)).hom) ≫ D.map f) = S.R₁.functor.map q := by
  rw [← cancel_mono (S.R₁.compare E).hom]
  have h := S.R₁_pairing_core E (S.R₁.functor.map q ≫ (S.R₁.compare E).hom) f hf
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  exact h

/-- The swapped splitting. -/
def swap : ClopenSplitting D D₂ D₁ where
  R₁ := S.R₂
  R₂ := S.R₁
  P₁ := S.P₂
  P₂ := S.P₁
  R₁_additive := S.R₂_additive
  R₂_additive := S.R₁_additive
  self₁ := S.self₂
  self₂ := S.self₁
  cross₁₂ := S.cross₂₁
  cross₂₁ := S.cross₁₂
  faithful f g h₁ h₂ := S.faithful f g h₂ h₁
  full a₁ a₂ := (S.full a₂ a₁).imp fun _ h => ⟨h.2, h.1⟩

/-- The second-piece counterpart of `R₁_pairing_of`. -/
theorem R₂_pairing_of (E : C) (q : E ⟶ D.obj E) (f : E ⟶ S.piece₂ E)
    (hf : S.R₂.functor.map f = (S.θ₂ E).inv) :
    S.R₂.functor.map (f ≫ (S.P₂.functor.map (S.R₂.functor.map q ≫ (S.R₂.compare E).hom) ≫
      (S.P₂.compare (S.R₂.functor.obj E)).hom) ≫ D.map f) = S.R₂.functor.map q :=
  S.swap.R₁_pairing_of E q f hf

theorem splitIso_pairing (E : C) (p₁ : S.piece₁ E ⟶ D.obj (S.piece₁ E))
    (p₂ : S.piece₂ E ⟶ D.obj (S.piece₂ E)) :
    (S.splitIso E).hom ≫
        ((biprod.fst ≫ p₁ ≫ D.map biprod.fst) + (biprod.snd ≫ p₂ ≫ D.map biprod.snd)) ≫
          D.map (S.splitIso E).hom =
      S.toPiece₁ E ≫ p₁ ≫ D.map (S.toPiece₁ E) + S.toPiece₂ E ≫ p₂ ≫ D.map (S.toPiece₂ E) := by
  rw [splitIso_hom, Preadditive.add_comp, Preadditive.comp_add]
  simp only [Category.assoc]
  rw [← Duality.map_comp, ← Duality.map_comp, biprod.lift_fst, biprod.lift_snd,
    biprod.lift_fst_assoc, biprod.lift_snd_assoc]

/-- **Clopen splitting of forms.** Every form is the orthogonal sum of the images
of its restrictions to the two pieces. -/
theorem isOrthogonalSum (B : D.Form) :
    (S.P₁.mapForm (S.R₁.mapForm B)).IsOrthogonalSum (S.P₂.mapForm (S.R₂.mapForm B)) B := by
  refine ⟨S.splitIso B.obj, (S.splitIso_pairing B.obj _ _).trans ?_⟩
  apply S.ext
  · rw [R₁_map_add, R₁_toPiece₂_comp, add_zero]
    exact S.R₁_pairing_of B.obj B.pairing.hom _ (S.R₁_toPiece₁ B.obj)
  · rw [R₂_map_add, R₂_toPiece₁_comp, zero_add]
    exact S.R₂_pairing_of B.obj B.pairing.hom _ (S.R₂_toPiece₂ B.obj)

end ClopenSplitting

end Submission.Obl.hs304_sphere_unit_degree
