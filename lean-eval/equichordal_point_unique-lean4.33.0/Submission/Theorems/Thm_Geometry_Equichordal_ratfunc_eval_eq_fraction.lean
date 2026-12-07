import Submission.P2M.Sol_355cd650882f4b26b43266e8c2cc1e33
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic
open Polynomial
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_eval_eq_fraction {K : Type*} [Field K] (p q : K[X]) (a : K)
    (hq : q.eval a ≠ 0) :
    RatFunc.eval (RingHom.id K) a
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval a / q.eval a := by
  first
    | (revert K p q a hq; exact @_root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution)
    | (revert K p q a hq; exact no_implicit_lambda% _root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution)
    | (revert K p q a hq; exact _root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution)
    | (apply _root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution <;> assumption)
    | exact _root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution
    | (intros; apply _root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution <;> assumption)
