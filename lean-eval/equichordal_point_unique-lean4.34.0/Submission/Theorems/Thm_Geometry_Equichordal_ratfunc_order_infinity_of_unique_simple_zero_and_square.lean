import Submission.P2M.Sol_f745a3a08b86494bbf3a55f02bae9fd7
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_order_infinity_of_unique_simple_zero_and_square {W f R : RatFunc ℂ} (hW : W ≠ 0) (hfW : f * W = 1)
    (hzero0 : ratFiniteOrder 0 W = 1)
    (honly : ∀ a : ℂ, 0 < ratFiniteOrder a W → a = 0)
    (hsquare : R ^ 2 = 1 + f ^ 2) : ratOrderAtInfinity W = 1 := by
  first
    | (revert W f R hW hfW hzero0 honly hsquare; exact @_root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution)
    | (revert W f R hW hfW hzero0 honly hsquare; exact no_implicit_lambda% _root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution)
    | (revert W f R hW hfW hzero0 honly hsquare; exact _root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution)
    | (apply _root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution <;> assumption)
    | exact _root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution
    | (intros; apply _root_.P2M_Sol_f745a3a08b86494bbf3a55f02bae9fd7.solution <;> assumption)
