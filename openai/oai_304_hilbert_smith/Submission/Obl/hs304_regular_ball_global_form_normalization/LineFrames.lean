import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

/-! Actual finite line coordinates and reflection of their Gram matrices. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v w

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- A finite line-coordinate resolution of an actual object. -/
structure LineFrame (P X : C) (ι : Type w) [Fintype ι] [DecidableEq ι] where
  inclusion : ι → (P ⟶ X)
  projection : ι → (X ⟶ P)
  total : ∑ i, projection i ≫ inclusion i = 𝟙 X
  component : ∀ i j, inclusion i ≫ projection j = if i = j then 𝟙 P else 0

namespace LineFrame

variable {P X Y Z : C}

/-- A finite coordinate resolution detects morphisms out of the object. -/
theorem hom_ext (F : LineFrame P X ι) {f g : X ⟶ Z}
    (h : ∀ i, F.inclusion i ≫ f = F.inclusion i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.total]
  simp only [Preadditive.sum_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

/-- The duals of a finite line-coordinate resolution detect maps into the dual. -/
theorem dual_hom_ext [HasShift C ℤ] (F : LineFrame P X ι) (D : Duality C)
    {f g : Z ⟶ D.obj X}
    (h : ∀ i, f ≫ D.map (F.inclusion i) = g ≫ D.map (F.inclusion i)) : f = g := by
  letI := D.additive
  have hD : ∑ i, D.map (F.inclusion i) ≫ D.map (F.projection i) = 𝟙 (D.obj X) := by
    calc
      _ = D.functor.map ((∑ i, F.projection i ≫ F.inclusion i).op) := by
        rw [op_sum, Functor.map_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact (D.map_comp _ _).symm
      _ = 𝟙 _ := by rw [F.total]; exact D.map_id X
  rw [← Category.comp_id f, ← Category.comp_id g, ← hD]
  simp only [Preadditive.comp_sum, ← Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]

/-- Change coordinates between two actual objects with the same finite line frame. -/
def transfer (F : LineFrame P X ι) (G : LineFrame P Y ι) : X ⟶ Y :=
  ∑ i, F.projection i ≫ G.inclusion i

@[reassoc] theorem inclusion_transfer (F : LineFrame P X ι) (G : LineFrame P Y ι) (i : ι) :
    F.inclusion i ≫ transfer F G = G.inclusion i := by
  calc
    _ = ∑ j, (F.inclusion i ≫ F.projection j) ≫ G.inclusion j := by
      simp only [transfer, Preadditive.comp_sum, Category.assoc]
    _ = G.inclusion i := by
      simp only [F.component, ite_comp, Category.id_comp, zero_comp]
      simp

/-- The two coordinate transfers are actual inverse arrows. -/
def coordinateIso (F : LineFrame P X ι) (G : LineFrame P Y ι) : X ≅ Y where
  hom := transfer F G
  inv := transfer G F
  hom_inv_id := by
    apply F.hom_ext
    intro i
    simp only [inclusion_transfer_assoc, inclusion_transfer, Category.comp_id]
  inv_hom_id := by
    apply G.hom_ext
    intro i
    simp only [inclusion_transfer_assoc, inclusion_transfer, Category.comp_id]

/-- Additive functors preserve every arrow of the actual finite coordinate frame. -/
def map {B : Type*} [Category B] [Preadditive B]
    (F : LineFrame P X ι) (G : C ⥤ B) [G.Additive] :
    LineFrame (G.obj P) (G.obj X) ι where
  inclusion i := G.map (F.inclusion i)
  projection i := G.map (F.projection i)
  total := by
    calc
      _ = G.map (∑ i, F.projection i ≫ F.inclusion i) := by
        simp only [Functor.map_sum, Functor.map_comp]
      _ = 𝟙 _ := by rw [F.total, G.map_id]
  component i j := by
    rw [← G.map_comp, F.component]
    split_ifs <;> simp only [G.map_id, G.map_zero]

/-- An underlying-object isomorphism transports the actual finite coordinates. -/
def transport (F : LineFrame P X ι) (e : X ≅ Y) : LineFrame P Y ι where
  inclusion i := F.inclusion i ≫ e.hom
  projection i := e.inv ≫ F.projection i
  total := by
    calc
      _ = e.inv ≫ (∑ i, F.projection i ≫ F.inclusion i) ≫ e.hom := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 _ := by rw [F.total]; simp
  component i j := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, F.component]

/-- Equality of all finite Gram entries gives an actual isometry, including
an explicit inverse coordinate map. -/
def isometryOfGram [HasShift C ℤ] {D : Duality C} (A B : D.Form)
    (F : LineFrame P A.obj ι) (G : LineFrame P B.obj ι)
    (h : ∀ i j, F.inclusion i ≫ A.pairing.hom ≫ D.map (F.inclusion j) =
      G.inclusion i ≫ B.pairing.hom ≫ D.map (G.inclusion j)) : A.Isometry B where
  iso := coordinateIso F G
  preserves := by
    apply F.hom_ext
    intro i
    apply F.dual_hom_ext D
    intro j
    simp only [coordinateIso, Category.assoc]
    rw [← Duality.map_comp, inclusion_transfer, inclusion_transfer_assoc]
    exact (h i j).symm

end LineFrame

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
