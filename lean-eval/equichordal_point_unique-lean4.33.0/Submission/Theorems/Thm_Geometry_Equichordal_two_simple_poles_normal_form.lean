import Submission.P2M.Sol_d7e16118456d490eb50f38c732fea4ef
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.two_simple_poles_normal_form {W f : RatFunc ℂ} (hW : W ≠ 0) (hfW : f * W = 1)
    (hzero0 : ratFiniteOrder 0 W = 1)
    (hzeroInf : ratOrderAtInfinity W = 1)
    (honly : ∀ a : ℂ, 0 < ratFiniteOrder a W → a = 0) :
    ∃ α β γ : ℂ, α ≠ 0 ∧ β ≠ 0 ∧
      f = RatFunc.C α * RatFunc.X -
        RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ := by
  first
    | (revert W f hW hfW hzero0 hzeroInf honly; exact @_root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution)
    | (revert W f hW hfW hzero0 hzeroInf honly; exact no_implicit_lambda% _root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution)
    | (revert W f hW hfW hzero0 hzeroInf honly; exact _root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution)
    | (apply _root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution <;> assumption)
    | exact _root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution
    | (intros; apply _root_.P2M_Sol_d7e16118456d490eb50f38c732fea4ef.solution <;> assumption)
