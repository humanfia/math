import Submission.P2M.Sol_24429ccb38ac4b1799f0fdc30eb70180
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic

open Polynomial Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_constant_of_square_and_no_finite_zero (W R : RatFunc ℂ) (hW : W ≠ 0)
    (hzero : ∀ a : ℂ, ratFiniteOrder a W ≤ 0)
    (hsquare : R ^ 2 = 1 + (W⁻¹) ^ 2) :
    ∃ c : ℂ, W = RatFunc.C c := by
  first
    | (revert W R hW hzero hsquare; exact @_root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution)
    | (revert W R hW hzero hsquare; exact no_implicit_lambda% _root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution)
    | (revert W R hW hzero hsquare; exact _root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution)
    | (apply _root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution <;> assumption)
    | exact _root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution
    | (intros; apply _root_.P2M_Sol_24429ccb38ac4b1799f0fdc30eb70180.solution <;> assumption)
