import Submission.P2M.Context_99090ede12f542298ac9935cb7fb4f59
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_eq_fraction
                                               
                                       
                                    
                     
                                                                 

open Filter Polynomial
open Geometry.Equichordal

private theorem polynomial_eventually_ne_zero {K : Type*} [Field K]
    (p : K[X]) (hp : p ≠ 0) : ∀ᶠ z in cofinite, p.eval z ≠ 0 := by
  rw [eventually_cofinite]
  simpa only [not_not, Polynomial.IsRoot.def] using Polynomial.finite_setOfPred_isRoot hp

theorem _root_.P2M_Sol_031866614f744761b392096deb051419.solution {K : Type*} [Field K] (r s : RatFunc K) :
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
  have hden (t : RatFunc K) := polynomial_eventually_ne_zero t.denom t.denom_ne_zero
  have hmul (t u : RatFunc K) :
      (fun z => RatFunc.eval (RingHom.id K) z (t * u)) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id K) z t * RatFunc.eval (RingHom.id K) z u) := by
    filter_upwards [hden t, hden u] with z htz huz
    exact RatFunc.eval_mul (RingHom.id K) z htz huz
  refine ⟨?_, hmul r s, ?_, ?_, ?_⟩
  · filter_upwards [hden r, hden s] with z hrz hsz
    exact RatFunc.eval_add (RingHom.id K) z hrz hsz
  · have hrepr : -r = algebraMap K[X] (RatFunc K) (-r.num) /
        algebraMap K[X] (RatFunc K) r.denom := by
      rw [map_neg, neg_div, RatFunc.num_div_denom]
    filter_upwards [hden r] with z hz
    rw [hrepr, ratfunc_eval_eq_fraction _ _ _ hz]
    simp only [Polynomial.eval_neg, neg_div, RatFunc.eval, Polynomial.eval₂_id]
  · by_cases hr : r = 0
    · simp only [hr, inv_zero, RatFunc.eval_zero]
      exact Filter.EventuallyEq.rfl
    · have hrepr : r⁻¹ = algebraMap K[X] (RatFunc K) r.denom /
          algebraMap K[X] (RatFunc K) r.num := by
        calc
          r⁻¹ = (algebraMap K[X] (RatFunc K) r.num /
              algebraMap K[X] (RatFunc K) r.denom)⁻¹ :=
            congrArg Inv.inv (RatFunc.num_div_denom r).symm
          _ = _ := inv_div _ _
      filter_upwards [polynomial_eventually_ne_zero r.num (RatFunc.num_ne_zero hr)] with z hz
      rw [hrepr, ratfunc_eval_eq_fraction _ _ _ hz]
      simp only [RatFunc.eval, Polynomial.eval₂_id, inv_div]
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [hmul (r ^ n) r, ih] with z hz hzn
      simpa only [pow_succ, hzn] using hz

