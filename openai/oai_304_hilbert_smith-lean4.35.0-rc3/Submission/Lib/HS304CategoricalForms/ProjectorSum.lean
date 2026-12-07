-- Adapted from: here:o004
import Submission.Lib.HS304CategoricalForms.Duality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Orthogonal projector sums at the level of categorical forms. -/

namespace Submission.Lib.HS304CategoricalForms

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Duality C} [D.functor.Additive]

namespace Duality

/-- The duals of the two inclusions are jointly monic. -/
theorem biprod_dual_hom_ext {X Y Z : C} (f g : Z ⟶ D.obj (X ⊞ Y))
    (h₀ : f ≫ D.map (biprod.inl : X ⟶ X ⊞ Y) =
      g ≫ D.map (biprod.inl : X ⟶ X ⊞ Y))
    (h₁ : f ≫ D.map (biprod.inr : Y ⟶ X ⊞ Y) =
      g ≫ D.map (biprod.inr : Y ⟶ X ⊞ Y)) : f = g := by
  have ht : ∀ h : Z ⟶ D.obj (X ⊞ Y),
      h = (h ≫ D.map (biprod.inl : X ⟶ X ⊞ Y)) ≫ D.map biprod.fst +
        (h ≫ D.map (biprod.inr : Y ⟶ X ⊞ Y)) ≫ D.map biprod.snd := by
    intro h
    calc
      h = h ≫ D.map (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
        rw [biprod.total, D.map_id, Category.comp_id]
      _ = _ := by
        simp only [Form.map_add, D.map_comp, Preadditive.comp_add, Category.assoc]
  rw [ht f, ht g, h₀, h₁]

/-- A block-diagonal pairing, with its domain and dual domain explicit. -/
noncomputable def binaryPairing {X Y : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y) :
    X ⊞ Y ⟶ D.obj (X ⊞ Y) :=
  (biprod.fst ≫ a ≫ D.map biprod.fst) + (biprod.snd ≫ b ≫ D.map biprod.snd)

omit [D.functor.Additive] in
theorem binaryPairing_eval {X Y Z Z' : C} (a : X ⟶ D.obj X) (b : Y ⟶ D.obj Y)
    (x : Z ⟶ X ⊞ Y) (y : Z' ⟶ X ⊞ Y) :
    x ≫ D.binaryPairing a b ≫ D.map y =
      (x ≫ biprod.fst) ≫ a ≫ D.map (y ≫ biprod.fst) +
        (x ≫ biprod.snd) ≫ b ≫ D.map (y ≫ biprod.snd) := by
  simp only [binaryPairing, D.map_comp, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc]

namespace Form

variable (A B : D.Form)

theorem orthogonal_pairing_eval {Z Z' : C}
    (x : Z ⟶ A.obj ⊞ B.obj) (y : Z' ⟶ A.obj ⊞ B.obj) :
    x ≫ (A.orthogonalSum B).pairing.hom ≫ D.map y =
      (x ≫ biprod.fst) ≫ A.pairing.hom ≫ D.map (y ≫ biprod.fst) +
        (x ≫ biprod.snd) ≫ B.pairing.hom ≫ D.map (y ≫ biprod.snd) := by
  simp only [orthogonalSum, orthogonalPairing, D.map_comp, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc]

/-- Exchange the two copies precisely on the image of an idempotent. -/
noncomputable def exchange (f : A.obj ⟶ A.obj) : A.obj ⊞ A.obj ⟶ A.obj ⊞ A.obj :=
  Biprod.ofComponents (𝟙 _ - f) f f (𝟙 _ - f)

omit [D.functor.Additive] in
theorem exchange_squared (f : A.obj ⟶ A.obj) (hf : f ≫ f = f) :
    A.exchange f ≫ A.exchange f = 𝟙 _ := by
  unfold exchange
  rw [Biprod.ofComponents_comp]
  have h₀ : (𝟙 A.obj - f) ≫ (𝟙 A.obj - f) + f ≫ f = 𝟙 _ := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, hf]
    abel
  have h₁ : (𝟙 A.obj - f) ≫ f + f ≫ (𝟙 A.obj - f) = 0 := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, hf, sub_self, add_zero]
  have h₂ : f ≫ (𝟙 A.obj - f) + (𝟙 A.obj - f) ≫ f = 0 := by
    rw [add_comm, h₁]
  have h₃ : f ≫ f + (𝟙 A.obj - f) ≫ (𝟙 A.obj - f) = 𝟙 _ := by
    rw [add_comm, h₀]
  rw [h₀, h₁, h₂, h₃]
  ext <;> simp

noncomputable def exchangeIso (f : A.obj ⟶ A.obj) (hf : f ≫ f = f) :
    A.obj ⊞ A.obj ≅ A.obj ⊞ A.obj where
  hom := A.exchange f
  inv := A.exchange f
  hom_inv_id := A.exchange_squared f hf
  inv_hom_id := A.exchange_squared f hf

omit [HasBinaryBiproducts C] [D.functor.Additive] in
theorem orthogonal_add_idempotent (e f : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f) (hef : e ≫ f = 0) (hfe : f ≫ e = 0) :
    (e + f) ≫ (e + f) = e + f := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, he, hf, hef, hfe,
    zero_add, add_zero]

omit [HasBinaryBiproducts C] in
theorem add_selfAdjoint (e f : A.obj ⟶ A.obj)
    (he : A.SelfAdjoint e) (hf : A.SelfAdjoint f) : A.SelfAdjoint (e + f) := by
  change e ≫ A.pairing.hom = A.pairing.hom ≫ D.map e at he
  change f ≫ A.pairing.hom = A.pairing.hom ≫ D.map f at hf
  change (e + f) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (e + f)
  simp only [map_add, Preadditive.add_comp, Preadditive.comp_add, he, hf]

/-- The signed forms of two orthogonal projectors combine by an actual
isometry on two copies of the original object. -/
noncomputable def orthogonal_projector_isometry (e f : A.obj ⟶ A.obj)
    (he : e ≫ e = e) (hf : f ≫ f = f)
    (hse : A.SelfAdjoint e) (hsf : A.SelfAdjoint f)
    (hef : e ≫ f = 0) (hfe : f ≫ e = 0) :
    ((A.projectorForm e he hse).orthogonalSum (A.projectorForm f hf hsf)).Isometry
      ((A.projectorForm (e + f) (A.orthogonal_add_idempotent e f he hf hef hfe)
        (A.add_selfAdjoint e f hse hsf)).orthogonalSum A.neg) where
  iso := A.exchangeIso f hf
  preserves := by
    let a := ((e + f) + (e + f) - 𝟙 A.obj) ≫ A.pairing.hom
    let b := -A.pairing.hom
    change A.exchange f ≫ D.binaryPairing a b ≫ D.map (A.exchange f) =
      D.binaryPairing ((e + e - 𝟙 _) ≫ A.pairing.hom) ((f + f - 𝟙 _) ≫ A.pairing.hom)
    have h_eval (i j : A.obj ⟶ A.obj ⊞ A.obj) :
        i ≫ A.exchange f ≫ D.binaryPairing a b ≫
            D.map (A.exchange f) ≫ D.map j =
          (i ≫ A.exchange f ≫ biprod.fst) ≫ a ≫
              D.map (j ≫ A.exchange f ≫ biprod.fst) +
            (i ≫ A.exchange f ≫ biprod.snd) ≫ b ≫
              D.map (j ≫ A.exchange f ≫ biprod.snd) := by
      calc
        _ = (i ≫ A.exchange f) ≫ D.binaryPairing a b ≫
            D.map (j ≫ A.exchange f) := by simp only [D.map_comp, Category.assoc]
        _ = _ := by
          simpa only [Category.assoc] using
            D.binaryPairing_eval a b (i ≫ A.exchange f) (j ≫ A.exchange f)
    change e ≫ A.pairing.hom = A.pairing.hom ≫ D.map e at hse
    change f ≫ A.pairing.hom = A.pairing.hom ≫ D.map f at hsf
    apply biprod.hom_ext'
    all_goals apply Duality.biprod_dual_hom_ext
    all_goals
      simp only [Category.assoc]
      rw [h_eval, D.binaryPairing_eval]
      simp only [exchange, Biprod.ofComponents_fst, Biprod.ofComponents_snd,
        Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd, zero_comp, zero_add, add_zero,
        Category.id_comp, Category.comp_id, a, b, map_add, map_sub, map_zero, D.map_id,
        Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_neg,
        Preadditive.neg_comp, Preadditive.comp_add, Preadditive.add_comp,
        Category.assoc, ← hsf, Category.id_comp, Category.comp_id,
        reassoc_of% hf, reassoc_of% hef, reassoc_of% hfe,
        zero_comp, comp_zero, add_zero, zero_add]
      abel

omit [HasBinaryBiproducts C] in
theorem map_sum {ι : Type*} {X Y : C} (s : Finset ι) (g : ι → (X ⟶ Y)) :
    D.map (∑ i ∈ s, g i) = ∑ i ∈ s, D.map (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero]
  | @insert a s ha ih => simp only [Finset.sum_insert ha, map_add, ih]

omit [HasBinaryBiproducts C] in
theorem sum_selfAdjoint {ι : Type*} (s : Finset ι) (e : ι → (A.obj ⟶ A.obj))
    (hs : ∀ i ∈ s, A.SelfAdjoint (e i)) : A.SelfAdjoint (∑ i ∈ s, e i) := by
  change (∑ i ∈ s, e i) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (∑ i ∈ s, e i)
  rw [Preadditive.sum_comp, map_sum, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact hs i hi

omit [HasBinaryBiproducts C] [D.functor.Additive] in
theorem orthogonal_sum_idempotent {ι : Type*} (s : Finset ι)
    (e : ι → (A.obj ⟶ A.obj)) (he : ∀ i ∈ s, e i ≫ e i = e i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i ≫ e j = 0) :
    (∑ i ∈ s, e i) ≫ (∑ i ∈ s, e i) = ∑ i ∈ s, e i := by
  classical
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · exact he i hi
  · intro j hj hji
    exact ho i hi j hj hji.symm
  · exact fun h => (h hi).elim

end Form
end Duality
end Submission.Lib.HS304CategoricalForms
