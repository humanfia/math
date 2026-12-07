import Submission.P2M.Sol_031866614f744761b392096deb051419
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
open Filter Polynomial
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.ratfunc_eval_cofinite_arithmetic {K : Type*} [Field K] (r s : RatFunc K) :
    (fun z => RatFunc.eval (RingHom.id K) z (r + s)) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id K) z r + RatFunc.eval (RingHom.id K) z s) ∧
    (fun z => RatFunc.eval (RingHom.id K) z (r * s)) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id K) z r * RatFunc.eval (RingHom.id K) z s) ∧
    (fun z => RatFunc.eval (RingHom.id K) z (-r)) =ᶠ[cofinite]
      (fun z => -RatFunc.eval (RingHom.id K) z r) ∧
    (fun z => RatFunc.eval (RingHom.id K) z r⁻¹) =ᶠ[cofinite]
      (fun z => (RatFunc.eval (RingHom.id K) z r)⁻¹) ∧
    (∀ n : ℕ, (fun z => RatFunc.eval (RingHom.id K) z (r ^ n)) =ᶠ[cofinite]
      (fun z => (RatFunc.eval (RingHom.id K) z r) ^ n)) := by
  first
    | (revert K r s; exact @_root_.P2M_Sol_031866614f744761b392096deb051419.solution)
    | (revert K r s; exact no_implicit_lambda% _root_.P2M_Sol_031866614f744761b392096deb051419.solution)
    | (revert K r s; exact _root_.P2M_Sol_031866614f744761b392096deb051419.solution)
    | (apply _root_.P2M_Sol_031866614f744761b392096deb051419.solution <;> assumption)
    | exact _root_.P2M_Sol_031866614f744761b392096deb051419.solution
    | (intros; apply _root_.P2M_Sol_031866614f744761b392096deb051419.solution <;> assumption)
