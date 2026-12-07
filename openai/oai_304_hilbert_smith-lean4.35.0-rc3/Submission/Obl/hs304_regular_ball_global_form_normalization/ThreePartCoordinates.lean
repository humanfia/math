import Submission.Obl.hs304_regular_ball_global_form_normalization.GradedPairingBlocks

/-! Four actual pairing blocks, independent of changes of summand coordinates. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

/-- The four actual blocks required for the hyperbolic-middle decomposition,
written in the given coordinates of the original actual form. -/
structure ThreePartZeros (A : D.Form) {X Y Z : C} (e : (X ⊞ Y) ⊞ Z ≅ A.obj) : Prop where
  middle_left : (biprod.inl ≫ e.hom) ≫ A.pairing.hom ≫ D.map (biprod.inr ≫ e.hom) = 0
  middle_right : (biprod.inr ≫ e.hom) ≫ A.pairing.hom ≫ D.map (biprod.inl ≫ e.hom) = 0
  negative : ((biprod.inl ≫ biprod.inl : X ⟶ _) ≫ e.hom) ≫ A.pairing.hom ≫
    D.map ((biprod.inl ≫ biprod.inl) ≫ e.hom) = 0
  positive : ((biprod.inr ≫ biprod.inl : Y ⟶ _) ≫ e.hom) ≫ A.pairing.hom ≫
    D.map ((biprod.inr ≫ biprod.inl) ≫ e.hom) = 0

/-- Precomposing either argument retains a literal zero pairing block. -/
theorem pairing_zero_precomp (A : D.Form) {X Y X' Y' : C}
    (i : X ⟶ A.obj) (k : Y ⟶ A.obj)
    (h : i ≫ A.pairing.hom ≫ D.map k = 0) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (f ≫ i) ≫ A.pairing.hom ≫ D.map (g ≫ k) = 0 := by
  simpa only [D.map_comp, Category.assoc, comp_zero, zero_comp] using
    congrArg (fun a => f ≫ a ≫ D.map g) h

/-- The four zero blocks survive independent actual isomorphisms of the
negative, positive and middle coordinates. -/
theorem ThreePartZeros.changeComponents {A : D.Form} {X Y Z X' Y' Z' : C}
    {e : (X ⊞ Y) ⊞ Z ≅ A.obj} (h : ThreePartZeros A e)
    (eX : X' ≅ X) (eY : Y' ≅ Y) (eZ : Z' ≅ Z) :
    ThreePartZeros A
      (biprod.mapIso (biprod.mapIso eX eY) eZ ≪≫ e) where
  middle_left := by
    simpa only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
      biprod.inl_map_assoc, biprod.inr_map_assoc] using
      pairing_zero_precomp A _ _ h.middle_left (biprod.map eX.hom eY.hom) eZ.hom
  middle_right := by
    simpa only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
      biprod.inl_map_assoc, biprod.inr_map_assoc] using
      pairing_zero_precomp A _ _ h.middle_right eZ.hom (biprod.map eX.hom eY.hom)
  negative := by
    simpa only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
      biprod.inl_map_assoc, biprod.inr_map_assoc] using
      pairing_zero_precomp A _ _ h.negative eX.hom eX.hom
  positive := by
    simpa only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc,
      biprod.inl_map_assoc, biprod.inr_map_assoc] using
      pairing_zero_precomp A _ _ h.positive eY.hom eY.hom

/-- A pairing-preserving actual isomorphism transports every pairing block. -/
theorem isometry_pairing_block {A B : D.Form} (e : A.Isometry B)
    {X Y : C} (i : X ⟶ A.obj) (k : Y ⟶ A.obj) :
    (i ≫ e.iso.hom) ≫ B.pairing.hom ≫ D.map (k ≫ e.iso.hom) =
      i ≫ A.pairing.hom ≫ D.map k := by
  calc
    _ = i ≫ (e.iso.hom ≫ B.pairing.hom ≫ D.map e.iso.hom) ≫ D.map k := by
      simp only [D.map_comp, Category.assoc]
    _ = _ := by rw [e.preserves]

/-- An actual isometry transports the four zero blocks with their coordinates. -/
theorem ThreePartZeros.mapIsometry {A B : D.Form} {X Y Z : C}
    {e : (X ⊞ Y) ⊞ Z ≅ A.obj} (h : ThreePartZeros A e) (f : A.Isometry B) :
    ThreePartZeros B (e ≪≫ f.iso) where
  middle_left := by
    simpa only [Iso.trans_hom, Category.assoc] using
      (isometry_pairing_block f (biprod.inl ≫ e.hom) (biprod.inr ≫ e.hom)).trans h.middle_left
  middle_right := by
    simpa only [Iso.trans_hom, Category.assoc] using
      (isometry_pairing_block f (biprod.inr ≫ e.hom) (biprod.inl ≫ e.hom)).trans h.middle_right
  negative := by
    simpa only [Iso.trans_hom, Category.assoc] using
      (isometry_pairing_block f ((biprod.inl ≫ biprod.inl : X ⟶ _) ≫ e.hom) ((biprod.inl ≫ biprod.inl : X ⟶ _) ≫ e.hom)).trans h.negative
  positive := by
    simpa only [Iso.trans_hom, Category.assoc] using
      (isometry_pairing_block f ((biprod.inr ≫ biprod.inl : Y ⟶ _) ≫ e.hom) ((biprod.inr ≫ biprod.inl : Y ⟶ _) ≫ e.hom)).trans h.positive

/-- Individual noncomplementary-degree zero blocks imply the four grouped
zero blocks of the actual three-part decomposition. -/
theorem ThreePartZeros.ofDegrees [HasFiniteBiproducts C] {ι : Type} [Fintype ι]
    (A : D.Form) (f : ι → C) (r : ι → ℤ) (e : (⨁ f) ≅ A.obj)
    (h : ∀ i k, r i + r k ≠ 0 →
      (biproduct.ι f i ≫ e.hom) ≫ A.pairing.hom ≫ D.map (biproduct.ι f k ≫ e.hom) = 0) :
    ThreePartZeros A (degreeThreePartIso f r ≪≫ e) := by
  have h' : ∀ i k, r i + r k ≠ 0 → biproduct.ι f i ≫
      (Form.transport A e).pairing.hom ≫ D.map (biproduct.ι f k) = 0 := by
    intro i k hik
    rw [transport_pairing_block]
    exact h i k hik
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Iso.trans_hom, Category.assoc, D.map_comp, Form.transport, Dual.mapIso] using
      degreeThreePart_middle_left_zero f r (Form.transport A e).pairing.hom h'
  · simpa only [Iso.trans_hom, Category.assoc, D.map_comp, Form.transport, Dual.mapIso] using
      degreeThreePart_middle_right_zero f r (Form.transport A e).pairing.hom h'
  · simpa only [Iso.trans_hom, Category.assoc, D.map_comp, Form.transport, Dual.mapIso] using
      degreeThreePart_negative_zero f r (Form.transport A e).pairing.hom h'
  · simpa only [Iso.trans_hom, Category.assoc, D.map_comp, Form.transport, Dual.mapIso] using
      degreeThreePart_positive_zero f r (Form.transport A e).pairing.hom h'

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
