import Submission.P2M.Sol_b6cb90ea5e6f47798465769b371dd0a9
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reciprocalDifference_eq_inv {μ b : ℂ} (hμ : μ ≠ 0) (hb : b ≠ 0)
    {X W A f R : RatFunc ℂ}
    (hinverse : f * W = 1)
    (hcross : (scaleRatFunc μ hμ X - RatFunc.C b) * scaleRatFunc μ hμ W =
      (scaleRatFunc μ hμ X + RatFunc.C b) * W)
    (hshift : scaleRatFunc μ hμ X = -X + A)
    (hRfD : R * A = f) :
    reciprocalDifference f μ hμ = (2 * RatFunc.C b * R)⁻¹ := by
  first
    | (revert μ b hμ hb X W A f R hinverse hcross hshift hRfD; exact @_root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution)
    | (revert μ b hμ hb X W A f R hinverse hcross hshift hRfD; exact no_implicit_lambda% _root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution)
    | (revert μ b hμ hb X W A f R hinverse hcross hshift hRfD; exact _root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution)
    | (apply _root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution <;> assumption)
    | exact _root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution
    | (intros; apply _root_.P2M_Sol_b6cb90ea5e6f47798465769b371dd0a9.solution <;> assumption)
