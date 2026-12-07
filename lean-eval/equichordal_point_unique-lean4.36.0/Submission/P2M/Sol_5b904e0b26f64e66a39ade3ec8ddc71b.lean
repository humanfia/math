import Submission.P2M.Context_2c0b416df26a4d308975bc353d31a842
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_eval_eq_fraction
                                                            
                                       
                                    
                     
                                                                 

open Filter Polynomial
open Geometry.Equichordal

theorem _root_.P2M_Sol_5b904e0b26f64e66a39ade3ec8ddc71b.solution (μ : ℂ) (hμ : μ ≠ 0) (r : RatFunc ℂ) :
    (fun z => RatFunc.eval (RingHom.id ℂ) z (scaleRatFunc μ hμ r)) =ᶠ[cofinite]
      (fun z => RatFunc.eval (RingHom.id ℂ) (μ * z) r) := by
  have hrepr : scaleRatFunc μ hμ r =
      algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ r.num) /
        algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ r.denom) := by
    unfold scaleRatFunc
    rw [RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply]
  have hden0 : scalePolynomial μ r.denom ≠ 0 := by
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr r.denom_ne_zero
  have hden : ∀ᶠ z in cofinite, (scalePolynomial μ r.denom).eval z ≠ 0 := by
    rw [eventually_cofinite]
    simpa only [not_not, Polynomial.IsRoot.def] using
      Polynomial.finite_setOfPred_isRoot hden0
  filter_upwards [hden] with z hz
  rw [hrepr, ratfunc_eval_eq_fraction _ _ _ hz]
  change (r.num.comp (C μ * X)).eval z / (r.denom.comp (C μ * X)).eval z = _
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, RatFunc.eval, Polynomial.eval₂_id]

