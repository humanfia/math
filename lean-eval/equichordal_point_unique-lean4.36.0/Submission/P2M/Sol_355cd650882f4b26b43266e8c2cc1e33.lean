import Submission.P2M.Context_1f4708146fef4af9a66864b5e8a45cac
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic
                                               
                     

open Polynomial

theorem _root_.P2M_Sol_355cd650882f4b26b43266e8c2cc1e33.solution {K : Type*} [Field K] (p q : K[X]) (a : K)
    (hq : q.eval a ≠ 0) :
    RatFunc.eval (RingHom.id K) a
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval a / q.eval a := by
  let r : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hq0 : q ≠ 0 := by intro h; simp [h] at hq
  have hrden : r.denom.eval a ≠ 0 := by
    intro hr
    exact hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (RatFunc.denom_div_dvd p q) hr)
  have hcross : r.num * q = p * r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  change r.num.eval a / r.denom.eval a = p.eval a / q.eval a
  apply (div_eq_div_iff hrden hq).mpr
  simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval a) hcross

