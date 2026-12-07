import Submission.PanelGram

noncomputable section

namespace Submission.PanelReflections

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagPanels
open Submission.PanelNormals

/-- The coroot functional of a panel normal. It is normalized to take
the value two on that normal, matching `Module.reflection`. -/
noncomputable def panelCoroot {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) : Module.Dual ℝ (E d) :=
  (2 / ‖panelNormal P hP hdiamond F i‖ ^ 2) •
    (innerₗ (E d)) (panelNormal P hP hdiamond F i)

@[simp]
theorem panelCoroot_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) (x : E d) :
    panelCoroot P hP hdiamond F i x =
      (2 / ‖panelNormal P hP hdiamond F i‖ ^ 2) *
        inner ℝ (panelNormal P hP hdiamond F i) x := by
  simp only [panelCoroot, LinearMap.smul_apply,
    innerₗ_apply_apply, smul_eq_mul]

/-- The panel coroot has the normalization required by the algebraic
reflection API. -/
theorem panelCoroot_apply_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    panelCoroot P hP hdiamond F i
        (panelNormal P hP hdiamond F i) =
      2 := by
  rw [panelCoroot_apply, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ 2
    (pow_ne_zero 2
      (norm_ne_zero_iff.mpr
        (panelNormal_ne_zero P hP hdiamond F i)))

/-- The geometric reflection in a panel hyperplane is exactly
Mathlib's algebraic reflection attached to the panel normal and
coroot. -/
theorem panelReflection_toLinearEquiv {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    (PanelNormals.panelHyperplane
        P hP hdiamond F i).reflection.toLinearEquiv =
      Module.reflection
        (panelCoroot_apply_self P hP hdiamond F i) := by
  apply LinearEquiv.ext
  intro x
  change (PanelNormals.panelHyperplane
      P hP hdiamond F i).reflection x =
    Module.reflection
      (panelCoroot_apply_self P hP hdiamond F i) x
  rw [PanelNormals.panelHyperplane,
    Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply,
    Module.reflection_apply,
    panelCoroot_apply]
  module

end Submission.PanelReflections
