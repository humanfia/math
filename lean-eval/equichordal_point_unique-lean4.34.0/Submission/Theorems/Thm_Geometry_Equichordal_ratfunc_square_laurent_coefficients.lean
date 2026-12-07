import Submission.P2M.Sol_29d5aa3baee448e5b73f5b83c5c933f6
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_square_laurent_coefficients {α β γ : ℂ} {f R : RatFunc ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hform : f = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ)
    (hsquare : R^2 = 1 + f^2) :
    γ = 0 ∧ 4 * α * β = 1 := by
  first
    | (revert α β γ f R hα hβ hform hsquare; exact @_root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution)
    | (revert α β γ f R hα hβ hform hsquare; exact no_implicit_lambda% _root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution)
    | (revert α β γ f R hα hβ hform hsquare; exact _root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution)
    | (apply _root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution <;> assumption)
    | exact _root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution
    | (intros; apply _root_.P2M_Sol_29d5aa3baee448e5b73f5b83c5c933f6.solution <;> assumption)
