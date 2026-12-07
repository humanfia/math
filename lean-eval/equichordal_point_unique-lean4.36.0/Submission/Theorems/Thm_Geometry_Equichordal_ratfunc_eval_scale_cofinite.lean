import Submission.P2M.Sol_5b904e0b26f64e66a39ade3ec8ddc71b
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
open Filter Polynomial
open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_eval_scale_cofinite (μ : ℂ) (hμ : μ ≠ 0) (r : RatFunc ℂ) :
    (fun z => RatFunc.eval (RingHom.id ℂ) z (scaleRatFunc μ hμ r)) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id ℂ) (μ * z) r) := by
  first
    | (revert μ hμ r; exact @_root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution)
    | (revert μ hμ r; exact no_implicit_lambda% _root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution)
    | (revert μ hμ r; exact _root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution)
    | (apply _root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution <;> assumption)
    | exact _root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution
    | (intros; apply _root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution <;> assumption)
