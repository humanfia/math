import Submission.P2M.Context_82b851967fa64cb2acce35baac6ec50b
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
                                               
                                       
                                    
                     

open Polynomial Filter Set

theorem _root_.P2M_Sol_3ec9ea1b81194aa299ce381a3c2957e8.solution {K : Type*} [Field K] [Infinite K] (r s : RatFunc K) :
    r = s ↔ (fun z => RatFunc.eval (RingHom.id K) z r) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id K) z s) := by
  constructor
  · rintro rfl
    exact Filter.EventuallyEq.rfl
  · intro h
    have hr : ∀ᶠ z in cofinite, r.denom.eval z ≠ 0 := by
      rw [eventually_cofinite]
      simpa only [not_not, Polynomial.IsRoot.def] using r.denom.finite_setOfPred_isRoot r.denom_ne_zero
    have hs : ∀ᶠ z in cofinite, s.denom.eval z ≠ 0 := by
      rw [eventually_cofinite]
      simpa only [not_not, Polynomial.IsRoot.def] using s.denom.finite_setOfPred_isRoot s.denom_ne_zero
    have hp : ∀ᶠ z in cofinite,
        (r.num * s.denom).eval z = (s.num * r.denom).eval z := by
      filter_upwards [h, hr, hs] with z hz hrz hsz
      change r.num.eval z / r.denom.eval z = s.num.eval z / s.denom.eval z at hz
      simpa only [Polynomial.eval_mul] using (div_eq_div_iff hrz hsz).mp hz
    have heq : r.num * s.denom = s.num * r.denom :=
      Polynomial.eq_of_infinite_eval_eq _ _ (frequently_cofinite_iff_infinite.mp hp.frequently)
    exact (RatFunc.num_mul_eq_mul_denom_iff s.denom_ne_zero).mp heq |>.trans
      (RatFunc.num_div_denom s)

