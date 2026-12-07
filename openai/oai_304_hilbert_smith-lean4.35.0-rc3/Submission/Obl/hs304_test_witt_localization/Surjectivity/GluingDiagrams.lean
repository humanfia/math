-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/GluingDiagrams.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304WittBridge
import Submission.Obl.hs304_shift_dense_double_relation_reflection.EssImage
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasBinaryBiproducts C]

noncomputable section

/-- The signed identification of the sum of the duals with the dual of a sum. -/
def signedDualBiprodIso (D : Duality C) (A B : C) :
    D.obj A ⊞ D.obj B ≅ D.obj (A ⊞ B) where
  hom := biprod.desc (D.map biprod.fst) (-D.map biprod.snd)
  inv := biprod.lift (D.map biprod.inl) (-D.map biprod.inr)
  hom_inv_id := by
    letI := D.additive
    ext <;> simp [Category.assoc, ← D.map_comp, Dual.map_zero']
  inv_hom_id := by
    letI := D.additive
    rw [biprod.lift_desc]
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    rw [← D.map_comp, ← D.map_comp, ← Dual.map_add', biprod.total, D.map_id]

@[simp, reassoc] theorem signedDualBiprodIso_hom_inl (D : Duality C) (A B : C) :
    (signedDualBiprodIso D A B).hom ≫ D.map (biprod.inl : A ⟶ A ⊞ B) =
      biprod.fst := by
  letI := D.additive
  ext <;> simp [signedDualBiprodIso, ← D.map_comp, Dual.map_zero']

@[simp, reassoc] theorem signedDualBiprodIso_hom_inr (D : Duality C) (A B : C) :
    (signedDualBiprodIso D A B).hom ≫ D.map (biprod.inr : B ⟶ A ⊞ B) =
      -biprod.snd := by
  letI := D.additive
  ext <;> simp [signedDualBiprodIso, ← D.map_comp, Dual.map_zero']

/-- The elementary change of coordinates whose first column is the diagonal. -/
def diagonalChangeIso (N : C) : N ⊞ N ≅ N ⊞ N where
  hom := biprod.lift biprod.fst (biprod.fst - biprod.snd)
  inv := biprod.lift biprod.fst (biprod.fst - biprod.snd)
  hom_inv_id := by ext <;> simp [Category.assoc]
  inv_hom_id := by ext <;> simp [Category.assoc]

variable [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C]

/-- The diagonal and difference maps form a split distinguished triangle. -/
theorem diagonalTriangle_distinguished (N : C) :
    Triangle.mk (biprod.lift (𝟙 N) (𝟙 N))
      (biprod.fst - biprod.snd) (0 : N ⟶ N⟦(1 : ℤ)⟧) ∈ distTriang C := by
  let T := Triangle.mk (biprod.lift (𝟙 N) (𝟙 N))
    (biprod.fst - biprod.snd) (0 : N ⟶ N⟦(1 : ℤ)⟧)
  let e : T ≅ binaryBiproductTriangle N N :=
    Triangle.isoMk _ _ (Iso.refl N) (diagonalChangeIso N) (Iso.refl N)
      (by
        change (biprod.lift (𝟙 N) (𝟙 N)) ≫ (diagonalChangeIso N).hom =
          𝟙 N ≫ biprod.inl
        ext <;> simp [diagonalChangeIso])
      (by
        change (biprod.fst - biprod.snd) ≫ 𝟙 N =
          (diagonalChangeIso N).hom ≫ biprod.snd
        simp [diagonalChangeIso])
      (by simp [T])
  exact isomorphic_distinguished _ (binaryBiproductTriangle_distinguished N N) _ e

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
