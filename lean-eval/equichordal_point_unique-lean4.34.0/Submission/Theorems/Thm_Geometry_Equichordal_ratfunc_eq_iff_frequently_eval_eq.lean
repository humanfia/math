import Submission.P2M.Sol_c3c0bdf836b243c399e86e763995194d
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Filter

open Polynomial Filter Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_eq_iff_frequently_eval_eq (r s : RatFunc ℂ) (a : ℂ) :
    r = s ↔ ∃ᶠ z in 𝓝[≠] a,
      RatFunc.eval (RingHom.id ℂ) z r = RatFunc.eval (RingHom.id ℂ) z s := by
  first
    | (revert r s a; exact @_root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution)
    | (revert r s a; exact no_implicit_lambda% _root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution)
    | (revert r s a; exact _root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution)
    | (apply _root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution <;> assumption)
    | exact _root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution
    | (intros; apply _root_.P2M_Sol_c3c0bdf836b243c399e86e763995194d.solution <;> assumption)
