-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/BallPlaneFrame.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.NormalizedTrace
import Submission.Lib.SquareTubeGeometry.Model

open Set Metric EuclideanGeometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

namespace BallPlaneFrame

abbrev Plane := ℝ × ℝ

/-- Product coordinates in which the longitudinal axis is the second
coordinate axis of the normalized diameter. -/
noncomputable def frame : Plane × ℝ ≃ₜ R3 :=
  (((Homeomorph.prodAssoc ℝ ℝ ℝ).trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm ℝ ℝ))).trans
    (Homeomorph.prodAssoc ℝ ℝ ℝ).symm).trans Submission.Lib.SquareTubeGeometry.horizontalHeight.symm

theorem frame_axis (t : ℝ) : frame (0,t) = t • axialPoint 1 := by
  rw [axial_smul,mul_one]
  rfl

/-- In the chart at the negative pole the inside of the ball has negative
height, and the opposite pole has height zero. -/
noncomputable def wall : Plane × ℝ ≃ₜ R3 :=
  ((Homeomorph.refl Plane).prodCongr ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (-1/2)))).trans frame

theorem wall_axis (t : ℝ) : wall (0,t) = axialPoint (-1/2-t) := rfl

theorem height (x : R3) : (wall.symm x).2 = -(1/2 + x 1) := by
  change -(-(-1/2)+x 1) = _
  ring

abbrev pole := axialPoint (-1)

noncomputable abbrev invertPole (x : R3) := inversion pole 1 x

theorem invert_invert (x : R3) : invertPole (invertPole x) = x := inversion_inversion _ one_ne_zero x

theorem invert_mark {x : R3} (hx : x ∈ range axialPoint) : invertPole x ∈ range axialPoint := by
  obtain ⟨t,rfl⟩ := hx
  apply axial_mem.mpr
  constructor <;> simp [invertPole,inversion,pole,axialPoint]

theorem invert_seam : invertPole (axialPoint (-1/2)) = axialPoint 1 := by
  have eq : axialPoint (-1/2) - pole = axialPoint (1/2) := by
    ext i
    fin_cases i <;> norm_num [pole,axialPoint]
  have dst : dist (axialPoint (-1/2)) pole = 1/2 := by rw [dist_eq_norm,eq,axial_norm]; norm_num
  change (1 / dist (axialPoint (-1/2)) pole)^2 • (axialPoint (-1/2)-pole) + pole = _
  rw [dst,eq,axial_smul]
  ext i
  fin_cases i <;> norm_num [axialPoint,pole]

theorem seam_ne_pole : axialPoint (-1/2) ≠ pole := by
  intro eq
  have bad := congrArg (fun x : R3 => x 1) eq
  norm_num [axialPoint,pole] at bad

theorem invert_sides {x : R3} (hx : x ≠ pole) :
    (‖invertPole x‖ < 1 ↔ (wall.symm x).2 < 0) ∧ (1 < ‖invertPole x‖ ↔ 0 < (wall.symm x).2) := by
  have dp : dist (0:R3) pole = 1 := by rw [dist_zero_left,axial_norm]; norm_num
  have h₀ : (0:R3) ≠ pole := dist_ne_zero.mp (by rw [dp]; exact one_ne_zero)
  have f₀ : invertPole 0 = 0 := inversion_of_mem_sphere dp
  have eq := dist_inversion_inversion hx h₀ (1:ℝ)
  change dist (invertPole x) (invertPole 0) = _ at eq
  rw [f₀,dist_zero_right,dist_zero_right,dp] at eq
  have norm : ‖invertPole x‖ = ‖x‖ / dist x pole := by simpa [div_eq_inv_mul] using eq
  have sq₁ := EuclideanSpace.real_norm_sq_eq x
  have sq₂ := EuclideanSpace.real_norm_sq_eq (x-pole)
  rw [Fin.sum_univ_three] at sq₁ sq₂
  change ‖x-pole‖^2 = (x 0-0)^2 + (x 1-(-1))^2 + (x 2-0)^2 at sq₂
  have nz := dist_pos.mpr hx
  rw [norm,div_lt_one nz,one_lt_div nz,dist_eq_norm,height]
  constructor
  · rw [← sq_lt_sq₀ (norm_nonneg x) (norm_nonneg (x-pole))]
    constructor <;> intro h <;> nlinarith [sq₁,sq₂]
  · rw [← sq_lt_sq₀ (norm_nonneg (x-pole)) (norm_nonneg x)]
    constructor <;> intro h <;> nlinarith [sq₁,sq₂]

end BallPlaneFrame

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
