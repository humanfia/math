import Submission.P2M.Sol_9827e4b7e62f452c9c1d5f6a37fa1f83
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexCenteredEndpointMap_fixed_points_multipliers {b : ℝ} (hb : 0 < b) (hbhalf : b < 1 / 2) :
    let μ : ℝ := (1 - 2 * b) / (1 + 2 * b)
    let U := complexCenteredEndpointMap (axisPoint b)
    let A₁ := complexifyPoint (axisPoint (-1 / 2))
    let A₂ := complexifyPoint (axisPoint (1 / 2))
    μ ∈ Set.Ioo 0 1 ∧
      A₁ ∈ complexEndpointFlipDomain (axisPoint b) ∧
      A₂ ∈ complexEndpointFlipDomain (axisPoint b) ∧
      U A₁ = A₁ ∧ U A₂ = A₂ ∧
      (∀ v : AffinePoint, fderiv ℂ U A₁ v = (-v.1, (μ : ℂ) * v.2)) ∧
      (∀ v : AffinePoint, fderiv ℂ U A₂ v = (-v.1, (μ : ℂ)⁻¹ * v.2)) := by
  first
    | (revert b hb hbhalf; exact @_root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution)
    | (revert b hb hbhalf; exact no_implicit_lambda% _root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution)
    | (revert b hb hbhalf; exact _root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution)
    | (apply _root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution <;> assumption)
    | exact _root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution
    | (intros; apply _root_.P2M_Sol_9827e4b7e62f452c9c1d5f6a37fa1f83.solution <;> assumption)
