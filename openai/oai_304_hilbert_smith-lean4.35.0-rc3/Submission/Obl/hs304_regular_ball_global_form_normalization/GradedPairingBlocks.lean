import Submission.Obl.hs304_regular_ball_global_form_normalization.BiproductPartitions
import Submission.Obl.hs304_regular_ball_global_form_normalization.ThreePartNormalForm

/-! From individual complementary-degree blocks to the four three-part identities. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  {D : Duality C} {ι : Type} [Fintype ι] (f : ι → C) (r : ι → ℤ)

/-- Pairing blocks of an actual transported form are literal pullbacks of
blocks of the original pairing. -/
theorem transport_pairing_block (A : D.Form) {W X Y : C} (e : W ≅ A.obj)
    (i : X ⟶ W) (k : Y ⟶ W) :
    i ≫ (Form.transport A e).pairing.hom ≫ D.map k =
      (i ≫ e.hom) ≫ A.pairing.hom ≫ D.map (k ≫ e.hom) := by
  change i ≫ (e.hom ≫ A.pairing.hom ≫ D.map e.hom) ≫ D.map k = _
  simp only [Duality.map_comp, Category.assoc]

/-- The actual graded splitting into negative, positive and zero coordinates. -/
def degreeThreePartIso :
    ((⨁ Subtype.restrict (fun i => r i < 0) f) ⊞
      (⨁ Subtype.restrict (fun i => 0 < r i) f)) ⊞
      (⨁ Subtype.restrict (fun i => r i = 0) f) ≅ ⨁ f :=
  biproductThreePartitionIso f (fun i => r i < 0) (fun i => 0 < r i) (fun i => r i = 0)
    (by intro i hi hk; omega) (by intro i hi hk; omega)
    (by intro i hi hk; omega) (by intro i; omega)

/-- Isotropy of the negative part follows from the individual graded blocks. -/
theorem degreeThreePart_negative_zero (a : (⨁ f) ⟶ D.obj (⨁ f))
    (h : ∀ i k, r i + r k ≠ 0 → biproduct.ι f i ≫ a ≫ D.map (biproduct.ι f k) = 0) :
    (biprod.inl ≫ biprod.inl : (⨁ Subtype.restrict (fun i => r i < 0) f) ⟶ _) ≫
      (degreeThreePartIso f r).hom ≫ a ≫ D.map
        ((biprod.inl ≫ biprod.inl) ≫ (degreeThreePartIso f r).hom) = 0 := by
  simpa only [degreeThreePartIso, biproductThreePartitionIso,
      Category.assoc, ← Duality.map_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc, zero_comp, comp_zero] using
    pairing_block_subtypes_zero f D a (fun i => r i < 0) (fun i => r i < 0)
      (fun i k => h i k (by have := i.property; have := k.property; omega))

/-- Isotropy of the positive part follows from the individual graded blocks. -/
theorem degreeThreePart_positive_zero (a : (⨁ f) ⟶ D.obj (⨁ f))
    (h : ∀ i k, r i + r k ≠ 0 → biproduct.ι f i ≫ a ≫ D.map (biproduct.ι f k) = 0) :
    (biprod.inr ≫ biprod.inl : (⨁ Subtype.restrict (fun i => 0 < r i) f) ⟶ _) ≫
      (degreeThreePartIso f r).hom ≫ a ≫ D.map
        ((biprod.inr ≫ biprod.inl) ≫ (degreeThreePartIso f r).hom) = 0 := by
  simpa only [degreeThreePartIso, biproductThreePartitionIso,
      Category.assoc, ← Duality.map_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc, zero_comp, comp_zero] using
    pairing_block_subtypes_zero f D a (fun i => 0 < r i) (fun i => 0 < r i)
      (fun i k => h i k (by have := i.property; have := k.property; omega))

/-- The outer part is orthogonal to the middle part. -/
theorem degreeThreePart_middle_left_zero (a : (⨁ f) ⟶ D.obj (⨁ f))
    (h : ∀ i k, r i + r k ≠ 0 → biproduct.ι f i ≫ a ≫ D.map (biproduct.ι f k) = 0) :
    biprod.inl ≫ (degreeThreePartIso f r).hom ≫ a ≫
      D.map (biprod.inr ≫ (degreeThreePartIso f r).hom) = 0 := by
  apply biprod.hom_ext'
  · simpa only [degreeThreePartIso, biproductThreePartitionIso,
      Category.assoc, ← Duality.map_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc, zero_comp, comp_zero] using
      pairing_block_subtypes_zero f D a (fun i => r i < 0) (fun i => r i = 0)
        (fun i k => h i k (by have := i.property; have := k.property; omega))
  · simpa only [degreeThreePartIso, biproductThreePartitionIso,
      Category.assoc, ← Duality.map_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc, zero_comp, comp_zero] using
      pairing_block_subtypes_zero f D a (fun i => 0 < r i) (fun i => r i = 0)
        (fun i k => h i k (by have := i.property; have := k.property; omega))

/-- The middle part is orthogonal to the outer part. -/
theorem degreeThreePart_middle_right_zero (a : (⨁ f) ⟶ D.obj (⨁ f))
    (h : ∀ i k, r i + r k ≠ 0 → biproduct.ι f i ≫ a ≫ D.map (biproduct.ι f k) = 0) :
    biprod.inr ≫ (degreeThreePartIso f r).hom ≫ a ≫
      D.map (biprod.inl ≫ (degreeThreePartIso f r).hom) = 0 := by
  apply dual_biprod_hom_ext
  · simpa only [degreeThreePartIso, biproductThreePartitionIso,
      Category.assoc, ← Duality.map_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc, zero_comp, comp_zero] using
      pairing_block_subtypes_zero f D a (fun i => r i = 0) (fun i => r i < 0)
        (fun i k => h i k (by have := i.property; have := k.property; omega))
  · simpa only [degreeThreePartIso, biproductThreePartitionIso,
      Category.assoc, ← Duality.map_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.inl_desc, biprod.inr_desc, zero_comp, comp_zero] using
      pairing_block_subtypes_zero f D a (fun i => r i = 0) (fun i => 0 < r i)
        (fun i k => h i k (by have := i.property; have := k.property; omega))

/-- Individual complementary-degree block identities suffice to classify the
actual form as one hyperbolic outside part and one actual middle form. -/
theorem graded_exists_hyperbolic_middle (A : D.Form) (e : (⨁ f) ≅ A.obj)
    (h : ∀ i k, r i + r k ≠ 0 →
      biproduct.ι f i ≫ (Form.transport A e).pairing.hom ≫ D.map (biproduct.ι f k) = 0) :
    ∃ B : D.Form, B.obj = (⨁ Subtype.restrict (fun i => r i = 0) f) ∧
      Nonempty (A.Isometry (Form.orthSum
        (Form.hyperbolic D (⨁ Subtype.restrict (fun i => r i < 0) f)) B)) := by
  let c := degreeThreePartIso f r
  let A₀ := Form.transport A e
  have hNZ := degreeThreePart_middle_left_zero f r A₀.pairing.hom h
  have hZN := degreeThreePart_middle_right_zero f r A₀.pairing.hom h
  have hNN := degreeThreePart_negative_zero f r A₀.pairing.hom h
  have hPP := degreeThreePart_positive_zero f r A₀.pairing.hom h
  apply exists_hyperbolic_middle A (c ≪≫ e)
  · simpa only [A₀, c, Form.transport, Iso.trans_hom, Dual.mapIso, Duality.map_comp, Category.assoc] using hNZ
  · simpa only [A₀, c, Form.transport, Iso.trans_hom, Dual.mapIso, Duality.map_comp, Category.assoc] using hZN
  · simpa only [A₀, c, Form.transport, Iso.trans_hom, Dual.mapIso, Duality.map_comp, Category.assoc] using hNN
  · simpa only [A₀, c, Form.transport, Iso.trans_hom, Dual.mapIso, Duality.map_comp, Category.assoc] using hPP

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
