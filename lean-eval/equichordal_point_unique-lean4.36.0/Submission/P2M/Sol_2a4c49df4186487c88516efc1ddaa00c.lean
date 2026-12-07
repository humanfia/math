import Submission.P2M.Context_1451e7d1eaca43f8bf04ec81b53e71d0
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal

private theorem flip_vertical (b : ℝ) (X : Plane) :
    (endpointFlip (axisPoint b) X) 1 =
      (1 - ‖X - axisPoint b‖⁻¹) * X 1 := by
  change X 1 - ‖X - axisPoint b‖⁻¹ * (X 1 - (axisPoint b) 1) = _
  have haxis : (axisPoint b) 1 = 0 := by simp [axisPoint]
  rw [haxis]
  ring

theorem _root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution {b : ℝ} {X : Plane} (hX : X ∈ dynDomain b) :
    (0 < (tdynFormula b X) 1 ↔ 0 < X 1) ∧
    ((tdynFormula b X) 1 < 0 ↔ X 1 < 0) := by
  let r : ℝ := ‖X - axisPoint b‖
  let s : ℝ := ‖endpointFlip (axisPoint b) X - axisPoint (-b)‖
  have hr0 : 0 < r := hX.1.1
  have hr1 : r < 1 := hX.1.2
  have hs0 : 0 < s := hX.2.1
  have hs1 : s < 1 := hX.2.2
  have hr : 1 - r⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hr0).mpr hr1)
  have hs : 1 - s⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hs0).mpr hs1)
  have hpos : 0 < (1 - s⁻¹) * (1 - r⁻¹) := mul_pos_of_neg_of_neg hs hr
  have heq : (tdynFormula b X) 1 = ((1 - s⁻¹) * (1 - r⁻¹)) * X 1 := by
    rw [tdynFormula, flip_vertical, flip_vertical]
    dsimp only [r, s]
    ring
  rw [heq]
  refine ⟨mul_pos_iff_of_pos_left hpos, ?_⟩
  simpa only [not_le] using not_congr (mul_nonneg_iff_of_pos_left hpos)

