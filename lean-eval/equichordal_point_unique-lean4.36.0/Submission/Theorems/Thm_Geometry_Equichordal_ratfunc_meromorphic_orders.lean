import Submission.P2M.Sol_954163a61a8d43259796a2ca75efddf0
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic
open Filter Topology Set Polynomial
open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_meromorphic_orders (r : RatFunc ℂ) (hr : r ≠ 0) :
    Meromorphic (fun z => RatFunc.eval (RingHom.id ℂ) z r) ∧
    (∀ a : ℂ, meromorphicOrderAt (fun z => RatFunc.eval (RingHom.id ℂ) z r) a =
      (ratFiniteOrder a r : WithTop ℤ)) ∧
    MeromorphicAt (fun z => RatFunc.eval (RingHom.id ℂ) z⁻¹ r) 0 ∧
    meromorphicOrderAt (fun z => RatFunc.eval (RingHom.id ℂ) z⁻¹ r) 0 =
      (ratOrderAtInfinity r : WithTop ℤ) := by
  first
    | (revert r hr; exact @_root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution)
    | (revert r hr; exact no_implicit_lambda% _root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution)
    | (revert r hr; exact _root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution)
    | (apply _root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution <;> assumption)
    | exact _root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution
    | (intros; apply _root_.P2M_Sol_954163a61a8d43259796a2ca75efddf0.solution <;> assumption)
