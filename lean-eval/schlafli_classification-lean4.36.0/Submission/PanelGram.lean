import Submission.PanelNormals

noncomputable section

namespace Submission.PanelGram

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagPanels
open Submission.PanelNormals

/-- The Gram matrix of the distinguished panel normals associated to a
base flag. -/
noncomputable def panelGram {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gram ℝ (panelNormal P hP hdiamond F)

@[simp]
theorem panelGram_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) :
    panelGram P hP hdiamond F i j =
      inner ℝ
        (panelNormal P hP hdiamond F i)
        (panelNormal P hP hdiamond F j) :=
  rfl

/-- Every diagonal entry is the squared norm of its nonzero panel
normal. -/
@[simp]
theorem panelGram_diagonal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    panelGram P hP hdiamond F i i =
      ‖panelNormal P hP hdiamond F i‖ ^ 2 := by
  rw [panelGram_apply, real_inner_self_eq_norm_sq]

/-- Nonconsecutive entries of the panel Gram matrix vanish. -/
theorem panelGram_eq_zero_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) (hij : i.val + 1 < j.val) :
    panelGram P hP hdiamond F i j = 0 :=
  inner_panelNormals_eq_zero_of_separated
    P hP hdiamond F i j hij

/-- The panel Gram matrix is positive definite because the panel
normals form a basis. -/
theorem panelGram_posDef {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag) :
    (panelGram P hP hdiamond F).PosDef :=
  Matrix.posDef_gram_of_linearIndependent
    (panelNormals_linearIndependent P hP hdiamond F)

end Submission.PanelGram
