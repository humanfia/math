import Submission.Obl.hs304_shift_dense_double_relation_reflection.Hyperbolic

/-! Orthogonal summands of a nonsingular symmetric form are nonsingular. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  {D : Duality C} {W X Y : C}

/-- Pullback preserves symmetry even when the pulling map is not invertible. -/
theorem pullbackPairing_symmetric (a : W ⟶ D.obj W)
    (ha : a = (D.eta W).hom ≫ D.map a) (i : X ⟶ W) :
    i ≫ a ≫ D.map i = (D.eta X).hom ≫ D.map (i ≫ a ≫ D.map i) := by
  calc
    i ≫ a ≫ D.map i = (i ≫ (D.eta W).hom) ≫ D.map a ≫ D.map i := by
      conv_lhs => rw [ha]
      simp only [Category.assoc]
    _ = _ := by
      simpa only [Duality.map_comp, Category.assoc] using
        congrArg (fun f => f ≫ D.map a ≫ D.map i) (Dual.bidual_naturality D i)

/-- A summand whose row and column factor through its restricted pairing
inherits an actual inverse pairing from the full inverse. -/
def summandPairingIso (a : W ≅ D.obj W) (i : X ⟶ W) (r : W ⟶ X)
    (hir : i ≫ r = 𝟙 X)
    (hrow : i ≫ a.hom = (i ≫ a.hom ≫ D.map i) ≫ D.map r)
    (hcol : a.hom ≫ D.map i = r ≫ (i ≫ a.hom ≫ D.map i)) : X ≅ D.obj X where
  hom := i ≫ a.hom ≫ D.map i
  inv := D.map r ≫ a.inv ≫ r
  hom_inv_id := by
    calc
      (i ≫ a.hom ≫ D.map i) ≫ (D.map r ≫ a.inv ≫ r) =
          (i ≫ a.hom) ≫ a.inv ≫ r := by
            simpa only [Category.assoc] using
              (congrArg (fun f => f ≫ a.inv ≫ r) hrow).symm
      _ = 𝟙 X := by simp [hir]
  inv_hom_id := by
    calc
      (D.map r ≫ a.inv ≫ r) ≫ (i ≫ a.hom ≫ D.map i) =
          D.map r ≫ a.inv ≫ (a.hom ≫ D.map i) := by
            simpa only [Category.assoc] using
              (congrArg (fun f => D.map r ≫ a.inv ≫ f) hcol).symm
      _ = 𝟙 (D.obj X) := by
        simp only [Iso.inv_hom_id_assoc, ← Duality.map_comp, hir, Duality.map_id]

variable [HasBinaryBiproducts C]

/-- The first row factors through its diagonal block when the cross block vanishes. -/
theorem orthogonal_first_row (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hXY : biprod.inl ≫ a.hom ≫ D.map biprod.inr = 0) :
    biprod.inl ≫ a.hom =
      (biprod.inl ≫ a.hom ≫ D.map biprod.inl) ≫ D.map biprod.fst := by
  apply dual_biprod_hom_ext
  · simp only [Category.assoc, ← Duality.map_comp, biprod.inl_fst_assoc]
  · simpa only [Category.assoc, ← Duality.map_comp, biprod.inr_fst_assoc,
      zero_comp, Dual.map_zero', comp_zero] using hXY

/-- The first column factors through its diagonal block when the cross block vanishes. -/
theorem orthogonal_first_column (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hYX : biprod.inr ≫ a.hom ≫ D.map biprod.inl = 0) :
    a.hom ≫ D.map biprod.inl =
      biprod.fst ≫ (biprod.inl ≫ a.hom ≫ D.map biprod.inl) := by
  apply biprod.hom_ext'
  · simp only [← Category.assoc, biprod.inl_fst, Category.id_comp]
  · simpa only [← Category.assoc, biprod.inr_fst, zero_comp] using hYX

/-- The second row factors through its diagonal block when the cross block vanishes. -/
theorem orthogonal_second_row (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hYX : biprod.inr ≫ a.hom ≫ D.map biprod.inl = 0) :
    biprod.inr ≫ a.hom =
      (biprod.inr ≫ a.hom ≫ D.map biprod.inr) ≫ D.map biprod.snd := by
  apply dual_biprod_hom_ext
  · simpa only [Category.assoc, ← Duality.map_comp, biprod.inl_snd_assoc,
      zero_comp, Dual.map_zero', comp_zero] using hYX
  · simp only [Category.assoc, ← Duality.map_comp, biprod.inr_snd_assoc]

/-- The second column factors through its diagonal block when the cross block vanishes. -/
theorem orthogonal_second_column (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hXY : biprod.inl ≫ a.hom ≫ D.map biprod.inr = 0) :
    a.hom ≫ D.map biprod.inr =
      biprod.snd ≫ (biprod.inr ≫ a.hom ≫ D.map biprod.inr) := by
  apply biprod.hom_ext'
  · simpa only [← Category.assoc, biprod.inl_snd, zero_comp] using hXY
  · simp only [← Category.assoc, biprod.inr_snd, Category.id_comp]

/-- The actual nonsingular form on the first orthogonal summand. -/
def orthogonalFirstForm (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (ha : a.hom = (D.eta (X ⊞ Y)).hom ≫ D.map a.hom)
    (hXY : biprod.inl ≫ a.hom ≫ D.map biprod.inr = 0)
    (hYX : biprod.inr ≫ a.hom ≫ D.map biprod.inl = 0) : D.Form where
  obj := X
  pairing := summandPairingIso a biprod.inl biprod.fst biprod.inl_fst
    (orthogonal_first_row a hXY) (orthogonal_first_column a hYX)
  symmetric := pullbackPairing_symmetric a.hom ha biprod.inl

/-- The actual nonsingular form on the second orthogonal summand. -/
def orthogonalSecondForm (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (ha : a.hom = (D.eta (X ⊞ Y)).hom ≫ D.map a.hom)
    (hXY : biprod.inl ≫ a.hom ≫ D.map biprod.inr = 0)
    (hYX : biprod.inr ≫ a.hom ≫ D.map biprod.inl = 0) : D.Form where
  obj := Y
  pairing := summandPairingIso a biprod.inr biprod.snd biprod.inr_snd
    (orthogonal_second_row a hYX) (orthogonal_second_column a hXY)
  symmetric := pullbackPairing_symmetric a.hom ha biprod.inr

/-- The two induced nonsingular forms recover the given form by an actual
orthogonal-sum isometry. -/
def orthogonalBiprodIsometry (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (ha : a.hom = (D.eta (X ⊞ Y)).hom ≫ D.map a.hom)
    (hXY : biprod.inl ≫ a.hom ≫ D.map biprod.inr = 0)
    (hYX : biprod.inr ≫ a.hom ≫ D.map biprod.inl = 0) :
    (show D.Form from {obj := X ⊞ Y, pairing := a, symmetric := ha}).Isometry
      (Form.orthSum (orthogonalFirstForm a ha hXY hYX)
        (orthogonalSecondForm a ha hXY hYX)) where
  iso := Iso.refl _
  preserves := by
    change 𝟙 _ ≫ blockPairing
      (biprod.inl ≫ a.hom ≫ D.map biprod.inl)
      (biprod.inr ≫ a.hom ≫ D.map biprod.inr) ≫ D.map (𝟙 _) = a.hom
    rw [Duality.map_id, Category.id_comp, Category.comp_id]
    apply dual_biprod_hom_ext
    · rw [blockPairing_map_inl]
      exact (orthogonal_first_column a hYX).symm
    · rw [blockPairing_map_inr]
      exact (orthogonal_second_column a hXY).symm

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
