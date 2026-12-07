import Submission.P2M.Context_0355996f4ccd417887035831ef8f1816
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
                                                            
                                                
                                                    
                                                          
                                              
                     

open Polynomial
open Geometry.Equichordal

namespace Geometry.Equichordal

private theorem scaleRatFunc_algebraMap (μ : ℂ) (hμ : μ ≠ 0) (p : ℂ[X]) :
    scaleRatFunc μ hμ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ p) := by
  have hscale : nonZeroDivisors (Polynomial ℂ) ≤
      (nonZeroDivisors (Polynomial ℂ)).comap (scalePolynomial μ) := by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_iff_ne_zero.mpr hμ)).not.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hq)
  change RatFunc.mapRingHom (scalePolynomial μ) hscale
      (algebraMap ℂ[X] (RatFunc ℂ) p) = _
  rw [RatFunc.coe_mapRingHom_eq_coe_map]
  calc
    RatFunc.map (scalePolynomial μ) hscale
        (algebraMap ℂ[X] (RatFunc ℂ) p) =
      RatFunc.map (scalePolynomial μ) hscale
        (algebraMap ℂ[X] (RatFunc ℂ) p /
          algebraMap ℂ[X] (RatFunc ℂ) (1 : ℂ[X])) := by simp
    _ = algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ p) /
        algebraMap ℂ[X] (RatFunc ℂ) (scalePolynomial μ 1) :=
      RatFunc.map_apply_div (scalePolynomial μ) hscale p 1
    _ = _ := by simp

private theorem scalePolynomial_comm (a b : ℂ) (p : ℂ[X]) :
    scalePolynomial a (scalePolynomial b p) =
      scalePolynomial b (scalePolynomial a p) := by
  change (p.comp (Polynomial.C b * Polynomial.X)).comp
      (Polynomial.C a * Polynomial.X) =
    (p.comp (Polynomial.C a * Polynomial.X)).comp
      (Polynomial.C b * Polynomial.X)
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
  congr 1
  simp
  ring

private theorem scaleRatFunc_comm
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (f : RatFunc ℂ) :
    scaleRatFunc a ha (scaleRatFunc b hb f) =
      scaleRatFunc b hb (scaleRatFunc a ha f) := by
  induction f using RatFunc.induction_on with
  | f p q hq =>
      simp only [map_div₀, scaleRatFunc_algebraMap]
      congr 1
      · exact congrArg (algebraMap ℂ[X] (RatFunc ℂ))
          (scalePolynomial_comm a b p)
      · exact congrArg (algebraMap ℂ[X] (RatFunc ℂ))
          (scalePolynomial_comm a b q)

end Geometry.Equichordal

theorem _root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution (e : ℂˣ) (f : RatFunc ℂ) (μ : ℂ) (hμ : μ ≠ 0) :
  reciprocalDifference (rescaleRat e f) μ hμ =
    rescaleRat e (reciprocalDifference f μ hμ) := by
  dsimp [reciprocalDifference, rescaleRat]
  rw [scaleRatFunc_comm μ⁻¹ (e : ℂ) (inv_ne_zero hμ) e.ne_zero]
  rw [scaleRatFunc_comm μ (e : ℂ) hμ e.ne_zero]
  simp only [map_add, map_sub, map_inv₀]

