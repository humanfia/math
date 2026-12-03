-- Adapted from: here:o165
-- Actual point coefficient development by x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.ScalarLineDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v u
noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [CategoryTheory.Linear ℝ C]
  {H : C ⥤ ModuleCat.{0} ℝ} [H.Linear ℝ] [H.Additive]
  {Q : ObjectProperty C} (D : Duality C)
  (hlinear : ∀ {A B : C} (r : ℝ) (f : A ⟶ B), D.map (r • f) = r • D.map f)
  (q : D.Form) (M : ScalarLineModel H Q q.obj)
  (hdual : ∀ A : C, Q A → Q (D.obj A))

/-- The specified actual line form has coefficient pairing one on the
coefficient-one vector, under its constructed canonical-evaluation duality. -/
theorem lineMiddleCompare_line_unit :
    lineMiddleCompare D hlinear q M hdual q.obj M.line_mem
      ((H.map q.pairing.hom) (M.coefficient.inv 1)) (M.coefficient.inv 1) = 1 := by
  have hv : M.vectors q.obj M.line_mem (𝟙 q.obj) = M.coefficient.inv 1 := by
    rw [M.vectors_apply, H.map_id]
    rfl
  have hu : (H.map q.pairing.hom) (M.coefficient.inv 1) =
      M.vectors (D.obj q.obj) (hdual q.obj M.line_mem) q.pairing.hom := by
    rw [M.vectors_apply]
  rw [hu, ← hv, lineMiddleCompare_eval]
  have hm : (𝟙 q.obj) ≫ (D.eta q.obj).hom ≫ D.map q.pairing.hom ≫ q.pairing.inv =
      𝟙 q.obj := by
    calc
      _ = q.pairing.hom ≫ q.pairing.inv := by
        simpa only [Category.id_comp, Category.assoc] using
          congrArg (fun f => f ≫ q.pairing.inv) q.symmetric.symm
      _ = _ := q.pairing.hom_inv_id
  rw [hm, H.map_id]
  change M.coefficient.hom (M.coefficient.inv 1) = 1
  exact congrArg (fun f : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => f 1)
    M.coefficient.inv_hom_id

end
end Submission.Lib.HS304PointWitt
