import Submission.Obl.hs304_witt_localization_rows.PositiveCone
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [Linear ℚ K]

/-- Two actual positive cone forms of the same symmetric morphism are
isometric, including when their chosen cone objects differ. -/
theorem positiveCone_isometry (D : Duality K) (hD : D.IsExact)
    {V : K} (s : V ⟶ D.obj V) (hs : s = (D.eta V).hom ≫ D.map s)
    (A B : (neighborDuality D hD).Form)
    (u : D.obj V ⟶ A.obj) (v : A.obj ⟶ V⟦(1 : ℤ)⟧)
    (u' : D.obj V ⟶ B.obj) (v' : B.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hT' : Triangle.mk s u' v' ∈ distTriang K)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧')
    (hB : B.pairing.hom ≫ (neighborDuality D hD).map u' =
      v' ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧') : Nonempty (A.Isometry B) := by
  let e := isoTriangleOfIso₁₂ (Triangle.mk s u v) (Triangle.mk s u' v') hT hT'
    (Iso.refl _) (Iso.refl _) (by simp)
  let k : A.obj ≅ B.obj := Triangle.π₃.mapIso e
  have hu : u ≫ k.hom = u' := by
    simpa [k, e] using e.hom.comm₂
  have hv : k.hom ≫ v' = v := by
    simpa [k, e] using e.hom.comm₃.symm
  let P := Form.transport B k
  have hP : P.pairing.hom ≫ (neighborDuality D hD).map u =
      v ≫ ((D.eta V).hom)⟦(1 : ℤ)⟧' := by
    change (k.hom ≫ B.pairing.hom ≫ (neighborDuality D hD).map k.hom) ≫
      (neighborDuality D hD).map u = _
    simp only [Category.assoc, ← Duality.map_comp, hu, hB]
    rw [← Category.assoc, hv]
  obtain ⟨a⟩ := isometry_of_positiveCone_square D hD s hs A u v hT hA
  obtain ⟨p⟩ := isometry_of_positiveCone_square D hD s hs P u v hT hP
  exact ⟨Form.Isometry.trans (Form.Isometry.trans a (Form.Isometry.symm p))
    (Form.transportIsometry B k)⟩

end

end Submission.Obl.hs304_witt_localization_rows
