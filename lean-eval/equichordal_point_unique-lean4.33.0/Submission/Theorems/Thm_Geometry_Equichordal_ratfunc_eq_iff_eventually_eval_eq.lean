import Submission.P2M.Sol_3ec9ea1b81194aa299ce381a3c2957e8
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
open Polynomial Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_eq_iff_eventually_eval_eq {K : Type*} [Field K] [Infinite K] (r s : RatFunc K) :
    r = s ↔ (fun z => RatFunc.eval (RingHom.id K) z r) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id K) z s) := by
  first
    | (revert K r s; exact @_root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution)
    | (revert K r s; exact no_implicit_lambda% _root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution)
    | (revert K r s; exact _root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution)
    | (apply _root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution <;> assumption)
    | exact _root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution
    | (intros; apply _root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution <;> assumption)
