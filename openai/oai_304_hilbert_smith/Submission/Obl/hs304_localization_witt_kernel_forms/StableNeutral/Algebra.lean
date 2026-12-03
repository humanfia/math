-- Adapted from this LOT tree, obligation o236, session x0852,
-- commit 9940df623106cbc9cc576351fe9d920729322133, file Submission/Obl/hs304_witt_zero_stably_neutral/Algebra.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Stabilization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open scoped ZeroObject
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C] {D : Duality C}

/-- Swapping the summands preserves their block pairing. -/
def sumComm (A B : D.Form) : (Form.orthSum A B).Isometry (Form.orthSum B A) where
  iso := biprod.braiding _ _
  preserves := by
    change _ ≫ blockPairing B.pairing.hom A.pairing.hom ≫ D.map _ =
      blockPairing A.pairing.hom B.pairing.hom
    rw [blockPairing_eval]
    simp only [biprod.braiding_hom, biprod.lift_fst, biprod.lift_snd]
    exact add_comm _ _

/-- Associating an orthogonal sum preserves its pairing. -/
def sumAssoc (A B E : D.Form) :
    (Form.orthSum (Form.orthSum A B) E).Isometry
      (Form.orthSum A (Form.orthSum B E)) where
  iso := biprod.associator _ _ _
  preserves := by
    change _ ≫ blockPairing A.pairing.hom (blockPairing B.pairing.hom E.pairing.hom) ≫
      D.map _ = blockPairing (blockPairing A.pairing.hom B.pairing.hom) E.pairing.hom
    rw [blockPairing_eval, blockPairing_eval]
    simp only [biprod.associator_hom, biprod.lift_fst, biprod.lift_snd,
      Category.assoc]
    simp only [blockPairing, Preadditive.comp_add, Preadditive.add_comp,
      Duality.map_comp, Category.assoc]
    exact (add_assoc _ _ _).symm

section Zero
variable [HasZeroObject C]

omit [HasBinaryBiproducts C] in
/-- Additivity carries the zero object to a zero object. -/
theorem dual_zero (D : Duality C) : IsZero (D.obj (0 : C)) := by
  rw [IsZero.iff_id_eq_zero]
  rw [← Duality.map_id]
  have h : (𝟙 (0 : C)) = 0 := (isZero_zero C).eq_of_src _ _
  rw [h, Dual.map_zero']

/-- The unique nonsingular form on the zero object. -/
def zeroForm (D : Duality C) : D.Form where
  obj := 0
  pairing := (isZero_zero C).iso (dual_zero D)
  symmetric := (isZero_zero C).eq_of_src _ _

/-- Removing a zero summand is an actual isometry. -/
def sumZero (A : D.Form) : (Form.orthSum A (zeroForm D)).Isometry A where
  iso := (isoBiprodZero (X := A.obj) (isZero_zero C)).symm
  preserves := by
    change (biprod.fst : A.obj ⊞ (0 : C) ⟶ A.obj) ≫ A.pairing.hom ≫ D.map biprod.fst =
      blockPairing A.pairing.hom (zeroForm D).pairing.hom
    have h : (zeroForm D).pairing.hom = 0 := (isZero_zero C).eq_of_src _ _
    simp only [blockPairing, h, Limits.zero_comp, Limits.comp_zero, add_zero]
    rfl

end Zero

section Neutral
variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Coordinates for the split diagonal triangle. -/
def diagonalIso (X : C) : X ⊞ X ≅ X ⊞ X where
  hom := biprod.lift (biprod.fst + biprod.snd) biprod.fst
  inv := biprod.lift biprod.snd (biprod.fst - biprod.snd)
  hom_inv_id := by ext <;> simp [Preadditive.comp_sub]
  inv_hom_id := by ext <;> simp [Preadditive.comp_add]

/-- A form and its negative have the diagonal split lagrangian.
The native duality has different data from the parallel categorical-form duality;
this is its direct split-triangle argument. -/
def diagonalLagrangian (A : D.Form) : (Form.orthSum A (Form.neg A)).Lagrangian where
  obj := A.obj
  inclusion := biprod.lift (𝟙 _) (𝟙 _)
  connecting := 0
  distinguished := by
    refine isomorphic_distinguished _
      (binaryBiproductTriangle_distinguished A.obj A.obj) _ ?_
    refine (Triangle.isoMk (binaryBiproductTriangle A.obj A.obj)
      ((Form.orthSum A (Form.neg A)).lagrangianTriangle A.obj
        (biprod.lift (𝟙 _) (𝟙 _)) 0)
      (Iso.refl _) (diagonalIso A.obj) A.pairing ?_ ?_ ?_).symm
    · change biprod.inl ≫ (diagonalIso A.obj).hom = 𝟙 _ ≫ biprod.lift (𝟙 _) (𝟙 _)
      ext <;> simp [diagonalIso, Preadditive.comp_add]
    · change biprod.snd ≫ A.pairing.hom = (diagonalIso A.obj).hom ≫
        (blockPairing A.pairing.hom (-A.pairing.hom) ≫ D.map (biprod.lift (𝟙 _) (𝟙 _)))
      simp only [blockPairing, Preadditive.add_comp, Category.assoc,
        ← Duality.map_comp, biprod.lift_fst, biprod.lift_snd, Duality.map_id,
        Category.comp_id, Preadditive.comp_neg, diagonalIso,
        Preadditive.comp_add, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
        Preadditive.add_comp]
      abel
    · change (0 : A.obj ⟶ A.obj⟦(1 : ℤ)⟧) ≫
        (shiftFunctor C (1 : ℤ)).map (𝟙 A.obj) = A.pairing.hom ≫ 0
      simp
  selfdual := by
    exact (Limits.zero_comp).trans
      (dualTriangle_mor₃_eq_zero D
        ((Form.orthSum A (Form.neg A)).lagrangianTriangle A.obj
          (biprod.lift (𝟙 _) (𝟙 _)) 0) rfl).symm

theorem diagonalNeutral (A : D.Form) : (Form.orthSum A (Form.neg A)).IsNeutral :=
  ⟨diagonalLagrangian A⟩

/-- The zero form is neutral. -/
theorem zeroNeutral (D : Duality C) : (zeroForm D).IsNeutral := by
  have e : (Form.neg (zeroForm D)).Isometry (zeroForm D) :=
    ⟨Iso.refl _, (isZero_zero C).eq_of_src _ _⟩
  exact Form.isNeutral_of_isometry
    (Form.Isometry.trans (Form.Isometry.sum (Form.Isometry.refl _) e) (sumZero _))
    (diagonalNeutral (zeroForm D))

end Neutral
end
end Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral
