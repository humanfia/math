import Submission.P2M.Sol_f2e37f767e8d49c8a195ebf9c73f1bf5
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.standard_reciprocalDifference_ne {μ : ℝ} (hμpos : 0 < μ) (hμlt : μ < 1)
    {R : RatFunc ℂ} (hR : R = standardRf ∨ R = -standardRf) :
    reciprocalDifference standardF (μ : ℂ) (by exact_mod_cast hμpos.ne') ≠
      RatFunc.C (((1 + μ) / (1 - μ) : ℝ) : ℂ) / R := by
  first
    | (revert μ hμpos hμlt R hR; exact @_root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution)
    | (revert μ hμpos hμlt R hR; exact no_implicit_lambda% _root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution)
    | (revert μ hμpos hμlt R hR; exact _root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution)
    | (apply _root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution <;> assumption)
    | exact _root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution
    | (intros; apply _root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution <;> assumption)
