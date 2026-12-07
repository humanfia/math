import Submission.Obl.hs304_shift_dense_double_relation_reflection.Hyperbolic

/-! Nonsingular off-diagonal symmetric pairings are actual hyperbolic forms. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C} {X Y : C}

/-- The row of an off-diagonal pairing factors through its cross block. -/
theorem offDiagonal_row (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hYY : biprod.inr ≫ a.hom ≫ D.map biprod.inr = 0) :
    biprod.inr ≫ a.hom =
      (biprod.inr ≫ a.hom ≫ D.map biprod.inl) ≫ D.map biprod.fst := by
  apply dual_biprod_hom_ext
  · simp only [Category.assoc, ← Duality.map_comp, biprod.inl_fst_assoc]
  · simpa only [Category.assoc, ← Duality.map_comp, biprod.inr_fst_assoc,
      Dual.map_zero', comp_zero, zero_comp] using hYY

/-- The column of an off-diagonal pairing factors through its cross block. -/
theorem offDiagonal_column (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hXX : biprod.inl ≫ a.hom ≫ D.map biprod.inl = 0) :
    a.hom ≫ D.map biprod.inl =
      biprod.snd ≫ (biprod.inr ≫ a.hom ≫ D.map biprod.inl) := by
  apply biprod.hom_ext'
  · simpa only [← Category.assoc, biprod.inl_snd, zero_comp] using hXX
  · simp only [← Category.assoc, biprod.inr_snd, Category.id_comp]

/-- Nonsingularity of the full off-diagonal pairing makes its cross block
an isomorphism; the inverse is extracted from the inverse full pairing. -/
def offDiagonalCrossIso (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (hXX : biprod.inl ≫ a.hom ≫ D.map biprod.inl = 0)
    (hYY : biprod.inr ≫ a.hom ≫ D.map biprod.inr = 0) : Y ≅ D.obj X where
  hom := biprod.inr ≫ a.hom ≫ D.map biprod.inl
  inv := D.map biprod.fst ≫ a.inv ≫ biprod.snd
  hom_inv_id := by
    calc
      (biprod.inr ≫ a.hom ≫ D.map biprod.inl) ≫
          (D.map biprod.fst ≫ a.inv ≫ biprod.snd) =
          (biprod.inr ≫ a.hom) ≫ a.inv ≫ biprod.snd := by
            simpa only [Category.assoc] using
              (congrArg (fun f => f ≫ a.inv ≫ biprod.snd)
                (offDiagonal_row a hYY)).symm
      _ = 𝟙 Y := by simp
  inv_hom_id := by
    calc
      (D.map biprod.fst ≫ a.inv ≫ biprod.snd) ≫
          (biprod.inr ≫ a.hom ≫ D.map biprod.inl) =
          D.map biprod.fst ≫ a.inv ≫ (a.hom ≫ D.map biprod.inl) := by
            simpa only [Category.assoc] using
              (congrArg (fun f => D.map biprod.fst ≫ a.inv ≫ f)
                (offDiagonal_column a hXX)).symm
      _ = 𝟙 (D.obj X) := by
        simp only [Iso.inv_hom_id_assoc, ← Duality.map_comp,
          biprod.inl_fst, Duality.map_id]

/-- Symmetry determines the other off-diagonal block by actual bidual
transport, including the chosen evaluation isomorphism. -/
theorem offDiagonal_transpose (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (ha : a.hom = (D.eta (X ⊞ Y)).hom ≫ D.map a.hom) :
    biprod.inl ≫ a.hom ≫ D.map biprod.inr =
      (D.eta X).hom ≫ D.map (biprod.inr ≫ a.hom ≫ D.map biprod.inl) := by
  calc
    biprod.inl ≫ a.hom ≫ D.map biprod.inr =
        (biprod.inl ≫ (D.eta (X ⊞ Y)).hom) ≫ D.map a.hom ≫ D.map biprod.inr := by
          conv_lhs => rw [ha]
          simp only [Category.assoc]
    _ = _ := by
      simpa only [Duality.map_comp, Category.assoc] using
        congrArg (fun f => f ≫ D.map a.hom ≫ D.map biprod.inr)
          (Dual.bidual_naturality D (biprod.inl : X ⟶ X ⊞ Y))

/-- An off-diagonal nonsingular symmetric pairing is isometric to the
canonical actual hyperbolic pairing, not merely Witt equivalent to it. -/
def offDiagonalHyperbolicIsometry (a : X ⊞ Y ≅ D.obj (X ⊞ Y))
    (ha : a.hom = (D.eta (X ⊞ Y)).hom ≫ D.map a.hom)
    (hXX : biprod.inl ≫ a.hom ≫ D.map biprod.inl = 0)
    (hYY : biprod.inr ≫ a.hom ≫ D.map biprod.inr = 0) :
    (show D.Form from {obj := X ⊞ Y, pairing := a, symmetric := ha}).Isometry
      (Form.hyperbolic D X) where
  iso := biprod.mapIso (Iso.refl X) (offDiagonalCrossIso a hXX hYY)
  preserves := by
    change biprod.map (𝟙 X) (offDiagonalCrossIso a hXX hYY).hom ≫
      hypPairing X ≫ D.map (biprod.map (𝟙 X) (offDiagonalCrossIso a hXX hYY).hom) = a.hom
    apply dual_biprod_hom_ext
    · simp only [Category.assoc]
      rw [← Duality.map_comp, biprod.inl_map, Category.id_comp,
        hypPairing_map_inl (D := D) X, biprod.map_snd]
      exact (offDiagonal_column a hXX).symm
    · simp only [Category.assoc]
      rw [← Duality.map_comp, biprod.inr_map, Duality.map_comp,
        reassoc_of% (hypPairing_map_inr (D := D) X), biprod.map_fst_assoc]
      simp only [Category.id_comp]
      apply biprod.hom_ext'
      · simpa only [biprod.inl_fst_assoc, offDiagonalCrossIso] using (offDiagonal_transpose a ha).symm
      · simpa only [biprod.inr_fst_assoc, zero_comp] using hYY.symm

/-- Two complementary isotropic summands of an actual form exhibit it as
an actual hyperbolic form. The input is only an underlying-object splitting. -/
def hyperbolicIsometryOfIsotropicSummands (A : D.Form) (e : X ⊞ Y ≅ A.obj)
    (hXX : (biprod.inl ≫ e.hom) ≫ A.pairing.hom ≫
      D.map (biprod.inl ≫ e.hom) = 0)
    (hYY : (biprod.inr ≫ e.hom) ≫ A.pairing.hom ≫
      D.map (biprod.inr ≫ e.hom) = 0) :
    A.Isometry (Form.hyperbolic D X) := by
  let A' := Form.transport A e
  have hXX' : biprod.inl ≫ A'.pairing.hom ≫ D.map biprod.inl = 0 := by
    change biprod.inl ≫ (e.hom ≫ A.pairing.hom ≫ D.map e.hom) ≫ D.map biprod.inl = 0
    simpa only [Duality.map_comp, Category.assoc] using hXX
  have hYY' : biprod.inr ≫ A'.pairing.hom ≫ D.map biprod.inr = 0 := by
    change biprod.inr ≫ (e.hom ≫ A.pairing.hom ≫ D.map e.hom) ≫ D.map biprod.inr = 0
    simpa only [Duality.map_comp, Category.assoc] using hYY
  exact Form.Isometry.trans (Form.Isometry.symm (Form.transportIsometry A e))
    (offDiagonalHyperbolicIsometry A'.pairing A'.symmetric hXX' hYY')

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
