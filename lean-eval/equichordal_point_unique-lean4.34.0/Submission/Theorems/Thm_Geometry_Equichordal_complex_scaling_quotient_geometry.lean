import Submission.P2M.Sol_b83de628c84f4ca6b28ac140036a083d
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling

open Topology Set
open Geometry.Equichordal
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_scaling_quotient_geometry (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
    (∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂˣ => n +ᵥ z)) ∧
      IsAddQuotientCoveringMap (complexScalingProjection μ hμ0.ne') ℤ ∧
      T2Space (ComplexScalingQuotient μ hμ0.ne') ∧
      CompactSpace (ComplexScalingQuotient μ hμ0.ne') ∧
      ConnectedSpace (ComplexScalingQuotient μ hμ0.ne') ∧
      ∀ z w : ℂˣ,
        complexScalingProjection μ hμ0.ne' z = complexScalingProjection μ hμ0.ne' w ↔
          ∃ n : ℤ, (w : ℂ) = (μ : ℂ) ^ n * (z : ℂ) := by
  first
    | (revert μ hμ0 hμ1; exact @_root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution)
    | (revert μ hμ0 hμ1; exact no_implicit_lambda% _root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution)
    | (revert μ hμ0 hμ1; exact _root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution)
    | (apply _root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution <;> assumption)
    | exact _root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution
    | (intros; apply _root_.P2M_Sol_b83de628c84f4ca6b28ac140036a083d.solution <;> assumption)
