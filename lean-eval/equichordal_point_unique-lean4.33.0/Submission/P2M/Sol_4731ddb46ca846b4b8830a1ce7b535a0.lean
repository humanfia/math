import Submission.P2M.Context_81c918dd93664812820627f6043ac80b
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

private noncomputable def planeComplexIso : Plane ≃ₗᵢ[ℝ] ℂ :=
  (Complex.orthonormalBasisOneI.repr).symm
private def xCoord (p : Plane) : ℝ := p 0
private def yCoord (p : Plane) : ℝ := p 1

variable {b : ℝ} {X : Plane}

private theorem axisPoint_norm_sub (x y : ℝ) :
    ‖axisPoint x - axisPoint y‖ = |x - y| := by
  have haxis (t : ℝ) : planeComplexIso (axisPoint t) = (t : ℂ) := by
    simp [planeComplexIso, axisPoint]
  calc
    ‖axisPoint x - axisPoint y‖ =
        ‖planeComplexIso (axisPoint x - axisPoint y)‖ :=
      (planeComplexIso.norm_map _).symm
    _ = ‖((x - y : ℝ) : ℂ)‖ := by rw [map_sub, haxis, haxis]; norm_cast
    _ = |x - y| := Complex.norm_real _

private theorem endpointFlip_axis_of_lt {x b : ℝ} (h : x < b) :
    endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x + 1) := by
  have hc : (b : ℂ) - (x : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast h.ne')
  unfold endpointFlip
  rw [axisPoint_norm_sub, abs_of_neg (sub_neg.mpr h)]
  apply planeComplexIso.injective
  simp only [map_sub, map_smul, map_sub]
  simp [planeComplexIso, axisPoint]
  have hd : (x : ℂ) - (b : ℂ) = -((b : ℂ) - (x : ℂ)) := by
    ring
  rw [hd, mul_neg, inv_mul_cancel₀ hc]
  ring

private theorem endpointFlip_axis_of_gt {x b : ℝ} (h : b < x) :
    endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x - 1) := by
  have hc : (x : ℂ) - (b : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast h.ne')
  unfold endpointFlip
  rw [axisPoint_norm_sub, abs_of_pos (sub_pos.mpr h)]
  apply planeComplexIso.injective
  simp only [map_sub, map_smul, map_sub]
  simp [planeComplexIso, axisPoint]
  field_simp [hc]

theorem _root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution (x b : ℝ) :
    ‖axisPoint x - axisPoint b‖ = |x - b| ∧
    (x < b → endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x + 1)) ∧
    (b < x → endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x - 1)) := by
  exact ⟨axisPoint_norm_sub x b, endpointFlip_axis_of_lt, endpointFlip_axis_of_gt⟩

