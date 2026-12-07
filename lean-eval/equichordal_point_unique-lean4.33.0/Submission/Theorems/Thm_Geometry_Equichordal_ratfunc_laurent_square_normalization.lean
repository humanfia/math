import Submission.P2M.Sol_414921cc4ad4473297191c14011a39ee
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_laurent_square_normalization {α β γ : ℂ} {f R : RatFunc ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hform : f = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ)
    (hsquare : R^2 = 1 + f^2) :
    ∃ e : ℂˣ, rescaleRat e f = standardF ∧
      (rescaleRat e R = standardRf ∨ rescaleRat e R = -standardRf) := by
  first
    | (revert α β γ f R hα hβ hform hsquare; exact @_root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution)
    | (revert α β γ f R hα hβ hform hsquare; exact no_implicit_lambda% _root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution)
    | (revert α β γ f R hα hβ hform hsquare; exact _root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution)
    | (apply _root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution <;> assumption)
    | exact _root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution
    | (intros; apply _root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution <;> assumption)
