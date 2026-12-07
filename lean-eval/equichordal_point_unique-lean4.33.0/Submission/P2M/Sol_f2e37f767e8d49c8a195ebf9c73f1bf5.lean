import Submission.P2M.Context_52f2f4e689b741bfa3e114b08b03f96b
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

private theorem scaleRatFunc_X (μ : ℂ) (hμ : μ ≠ 0) :
    scaleRatFunc μ hμ RatFunc.X = RatFunc.C μ * RatFunc.X := by
  rw [← RatFunc.algebraMap_X]
  rw [scaleRatFunc_algebraMap]
  simp [scalePolynomial, Polynomial.compRingHom]

private theorem scaleRatFunc_C (μ : ℂ) (hμ : μ ≠ 0) (c : ℂ) :
    scaleRatFunc μ hμ (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C]
  rw [scaleRatFunc_algebraMap]
  simp [scalePolynomial, Polynomial.compRingHom]

private theorem p14_crossmultiplied_polynomial_core
    {μ : ℂ} (hμ : μ ≠ 1) :
    Polynomial.C μ * (Polynomial.X^2 + 1)^2 ≠
      (Polynomial.X^2 + Polynomial.C μ) *
        (Polynomial.C μ * Polynomial.X^2 + 1) := by
  intro h
  have hc := congrArg (Polynomial.eval (1 : ℂ)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hc
  have hs : (μ - 1)^2 = 0 := by
    linear_combination -hc
  exact hμ (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))

private theorem p14_negative_crossmultiplied_polynomial_core
    {μ : ℝ} (hμ : 0 < μ) :
    Polynomial.C (μ : ℂ) * (Polynomial.X^2 + 1)^2 ≠
      -((Polynomial.X^2 + Polynomial.C (μ : ℂ)) *
        (Polynomial.C (μ : ℂ) * Polynomial.X^2 + 1)) := by
  intro h
  have hc := congrArg (Polynomial.eval (0 : ℂ)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_neg, zero_pow (by omega : 2 ≠ 0), zero_add,
    mul_one, one_pow] at hc
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have htwo : (2 : ℂ) * (μ : ℂ) = 0 := by
    linear_combination hc
  exact hμc (by simpa using (mul_eq_zero.mp htwo).resolve_left (by norm_num))

private theorem ratfunc_X_sq_add_C_ne_zero (c : ℂ) :
    (RatFunc.X ^ 2 + RatFunc.C c : RatFunc ℂ) ≠ 0 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C c : ℂ[X]).degree = 2 := by
    compute_degree <;> norm_num
  have hp : (Polynomial.X ^ 2 + Polynomial.C c : ℂ[X]) ≠ 0 :=
    Polynomial.degree_ne_bot.mp (by rw [hdeg]; norm_num)
  simpa only [map_add, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_zero] using (RatFunc.algebraMap_injective ℂ).ne hp

private theorem ratfunc_C_mul_X_sq_add_one_ne_zero
    (c : ℂ) (hc : c ≠ 0) :
    (RatFunc.C c * RatFunc.X ^ 2 + 1 : RatFunc ℂ) ≠ 0 := by
  have hdeg :
      (Polynomial.C c * Polynomial.X ^ 2 + 1 : ℂ[X]).degree = 2 := by
    compute_degree <;> norm_num [hc]
  have hp : (Polynomial.C c * Polynomial.X ^ 2 + 1 : ℂ[X]) ≠ 0 :=
    Polynomial.degree_ne_bot.mp (by rw [hdeg]; norm_num)
  simpa only [map_add, map_mul, map_pow, map_one,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_zero] using
      (RatFunc.algebraMap_injective ℂ).ne hp

end Geometry.Equichordal

theorem _root_.P2M_Sol_f2e37f767e8d49c8a195ebf9c73f1bf5.solution {μ : ℝ} (hμpos : 0 < μ) (hμlt : μ < 1)
    {R : RatFunc ℂ} (hR : R = standardRf ∨ R = -standardRf) :
    reciprocalDifference standardF (μ : ℂ) (by exact_mod_cast hμpos.ne') ≠
      RatFunc.C (((1 + μ) / (1 - μ) : ℝ) : ℂ) / R := by
  intro hid
  have hμ : (μ : ℂ) ≠ 0 := by exact_mod_cast hμpos.ne'
  have hμ1 : (μ : ℂ) ≠ 1 := by exact_mod_cast hμlt.ne
  have hCμ1 : RatFunc.C (μ : ℂ) ≠ 1 := by
    intro h
    apply hμ1
    apply RatFunc.C_injective
    simpa only [map_one] using h
  have hOneMinus : (1 - RatFunc.C (μ : ℂ) : RatFunc ℂ) ≠ 0 :=
    sub_ne_zero.mpr hCμ1.symm
  have hμneg : (μ : ℂ) ≠ -1 := by
    exact_mod_cast (by nlinarith [hμpos] : μ ≠ -1)
  have hCμneg : RatFunc.C (μ : ℂ) ≠ -1 := by
    intro h
    apply hμneg
    apply RatFunc.C_injective
    simpa only [map_neg, map_one] using h
  have hOnePlus : (1 + RatFunc.C (μ : ℂ) : RatFunc ℂ) ≠ 0 := by
    intro h
    apply hCμneg
    linear_combination h
  have hFactor :
      (1 - RatFunc.C (μ : ℂ)) ^ 2 *
          (1 + RatFunc.C (μ : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hOneMinus) hOnePlus
  have hA :
      RatFunc.X ^ 2 - RatFunc.C (μ : ℂ) ^ 2 -
          RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) ≠ 0 := by
    rw [show RatFunc.X ^ 2 - RatFunc.C (μ : ℂ) ^ 2 -
        RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) =
      (1 - RatFunc.C (μ : ℂ)) *
        (RatFunc.X ^ 2 + RatFunc.C (μ : ℂ)) by ring]
    exact mul_ne_zero hOneMinus (ratfunc_X_sq_add_C_ne_zero _)
  have hB :
      RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) -
          (RatFunc.C (μ : ℂ) ^ 2 * RatFunc.X ^ 2 - 1) ≠ 0 := by
    rw [show RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) -
        (RatFunc.C (μ : ℂ) ^ 2 * RatFunc.X ^ 2 - 1) =
      (1 - RatFunc.C (μ : ℂ)) *
        (RatFunc.C (μ : ℂ) * RatFunc.X ^ 2 + 1) by ring]
    exact mul_ne_zero hOneMinus
      (ratfunc_C_mul_X_sq_add_one_ne_zero _ hμ)
  have hC : (RatFunc.X ^ 2 + 1 : RatFunc ℂ) ≠ 0 := by
    simpa only [map_one] using ratfunc_X_sq_add_C_ne_zero (1 : ℂ)
  have hCoeffC :
      ((((1 + μ) / (1 - μ) : ℝ) : ℂ)) =
        (1 + (μ : ℂ)) / (1 - (μ : ℂ)) := by
    norm_num
  have hCoeff :
      RatFunc.C (((1 + μ) / (1 - μ) : ℝ) : ℂ) =
        (1 + RatFunc.C (μ : ℂ)) /
          (1 - RatFunc.C (μ : ℂ)) := by
    rw [hCoeffC, map_div₀, map_add, map_sub, map_one]
  rcases hR with hpos | hneg
  · have h := hid
    rw [hpos] at h
    dsimp [reciprocalDifference, standardF, standardRf] at h
    simp only [map_sub, map_div₀, map_inv₀,
      scaleRatFunc_X, scaleRatFunc_C] at h
    rw [hCoeff] at h
    apply p14_crossmultiplied_polynomial_core hμ1
    apply RatFunc.algebraMap_injective
    simp only [map_mul, map_add, map_pow, map_one,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp [hμ, hμ1, hA, hB, hC, hOneMinus,
      RatFunc.X_ne_zero] at h
    apply (mul_left_cancel₀ hFactor)
    calc
      ((1 - RatFunc.C (μ : ℂ)) ^ 2 *
          (1 + RatFunc.C (μ : ℂ))) *
          (RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 + 1) ^ 2) =
        RatFunc.C (μ : ℂ) *
          (RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) -
              (RatFunc.C (μ : ℂ) ^ 2 * RatFunc.X ^ 2 - 1) +
            (RatFunc.X ^ 2 - RatFunc.C (μ : ℂ) ^ 2 -
              RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1))) *
            (1 - RatFunc.C (μ : ℂ)) * (RatFunc.X ^ 2 + 1) := by ring
      _ = (RatFunc.X ^ 2 - RatFunc.C (μ : ℂ) ^ 2 -
            RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1)) *
          (RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) -
            (RatFunc.C (μ : ℂ) ^ 2 * RatFunc.X ^ 2 - 1)) *
          (1 + RatFunc.C (μ : ℂ)) := h
      _ = ((1 - RatFunc.C (μ : ℂ)) ^ 2 *
          (1 + RatFunc.C (μ : ℂ))) *
        ((RatFunc.X ^ 2 + RatFunc.C (μ : ℂ)) *
          (RatFunc.C (μ : ℂ) * RatFunc.X ^ 2 + 1)) := by ring
  · have h := hid
    rw [hneg] at h
    dsimp [reciprocalDifference, standardF, standardRf] at h
    simp only [map_sub, map_div₀, map_inv₀,
      scaleRatFunc_X, scaleRatFunc_C] at h
    rw [hCoeff] at h
    apply p14_negative_crossmultiplied_polynomial_core hμpos
    apply RatFunc.algebraMap_injective
    simp only [map_neg, map_mul, map_add, map_pow, map_one,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp [hμ, hμ1, hA, hB, hC, hOneMinus,
      RatFunc.X_ne_zero] at h
    apply (mul_left_cancel₀ hFactor)
    calc
      ((1 - RatFunc.C (μ : ℂ)) ^ 2 *
          (1 + RatFunc.C (μ : ℂ))) *
          (RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 + 1) ^ 2) =
        RatFunc.C (μ : ℂ) *
          (RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) -
              (RatFunc.C (μ : ℂ) ^ 2 * RatFunc.X ^ 2 - 1) +
            (RatFunc.X ^ 2 - RatFunc.C (μ : ℂ) ^ 2 -
              RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1))) *
            (1 - RatFunc.C (μ : ℂ)) * (RatFunc.X ^ 2 + 1) := by ring
      _ = -((RatFunc.X ^ 2 - RatFunc.C (μ : ℂ) ^ 2 -
            RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1)) *
          (RatFunc.C (μ : ℂ) * (RatFunc.X ^ 2 - 1) -
            (RatFunc.C (μ : ℂ) ^ 2 * RatFunc.X ^ 2 - 1)) *
          (1 + RatFunc.C (μ : ℂ))) := h
      _ = ((1 - RatFunc.C (μ : ℂ)) ^ 2 *
          (1 + RatFunc.C (μ : ℂ))) *
        (-((RatFunc.X ^ 2 + RatFunc.C (μ : ℂ)) *
          (RatFunc.C (μ : ℂ) * RatFunc.X ^ 2 + 1))) := by ring

