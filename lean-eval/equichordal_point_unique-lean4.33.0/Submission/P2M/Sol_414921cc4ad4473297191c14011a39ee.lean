import Submission.P2M.Context_fbcd1058c54e4b028a249d49aa67c6f7
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_ratfunc_square_laurent_coefficients
                                                            
                                                
                                                    
                                                          
                                              
                     
                                                                            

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

private theorem normalize_laurent {α β γ : ℂ} {f : RatFunc ℂ}
    (hα : α ≠ 0)
    (hform : f = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ)
    (hcoeff : γ = 0 ∧ 4 * α * β = 1) :
    ∃ e : ℂˣ, rescaleRat e f = standardF := by
  let a : ℂ := 2 * α
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) hα
  let u : ℂˣ := Units.mk0 a ha
  let e : ℂˣ := u⁻¹
  have he : (e : ℂ) = a⁻¹ := by simp [e, u]
  have hαe : α * (e : ℂ) = (2 : ℂ)⁻¹ := by
    rw [he]
    dsimp [a]
    field_simp [hα]
  have hβe : β * (e : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [he, inv_inv]
    dsimp [a]
    calc
      β * (2 * α) = (4 * α * β) / 2 := by ring
      _ = 1 / 2 := by rw [hcoeff.2]
      _ = (2 : ℂ)⁻¹ := by norm_num
  have hCαe : RatFunc.C α * RatFunc.C (e : ℂ) =
      RatFunc.C (2 : ℂ)⁻¹ := by
    rw [← map_mul, hαe]
  have hCβe : RatFunc.C β * (RatFunc.C (e : ℂ))⁻¹ =
      RatFunc.C (2 : ℂ)⁻¹ := by
    rw [← map_inv₀ RatFunc.C, ← map_mul, hβe]
  refine ⟨e, ?_⟩
  rw [hform]
  simp only [rescaleRat, map_sub, map_add, map_mul, map_inv₀,
    scaleRatFunc_C, scaleRatFunc_X, hcoeff.1, map_zero]
  simp only [add_zero]
  have hInv :
      (RatFunc.C (e : ℂ) * RatFunc.X)⁻¹ =
        (RatFunc.C (e : ℂ))⁻¹ * RatFunc.X⁻¹ := by
    simp [mul_comm]
  calc
    RatFunc.C α * (RatFunc.C (e : ℂ) * RatFunc.X) -
        RatFunc.C β * (RatFunc.C (e : ℂ) * RatFunc.X)⁻¹ =
      (RatFunc.C α * RatFunc.C (e : ℂ)) * RatFunc.X -
        (RatFunc.C β * (RatFunc.C (e : ℂ))⁻¹) * RatFunc.X⁻¹ := by
          rw [hInv]
          ring
    _ = RatFunc.C (2 : ℂ)⁻¹ * RatFunc.X -
        RatFunc.C (2 : ℂ)⁻¹ * RatFunc.X⁻¹ := by rw [hCαe, hCβe]
    _ = standardF := by
      dsimp [standardF]
      norm_num
      field_simp

private theorem normalized_root_sign {f R : RatFunc ℂ}
    (hsquare : R^2 = 1 + f^2) (e : ℂˣ)
    (hf : rescaleRat e f = standardF) :
    rescaleRat e R = standardRf ∨ rescaleRat e R = -standardRf := by
  have hmap := congrArg (scaleRatFunc (e : ℂ) e.ne_zero) hsquare
  simp only [map_pow, map_add, map_one] at hmap
  change rescaleRat e R ^ 2 = 1 + rescaleRat e f ^ 2 at hmap
  rw [hf] at hmap
  have hstandard : standardRf ^ 2 = 1 + standardF ^ 2 := by
    dsimp [standardRf, standardF]
    field_simp [RatFunc.X_ne_zero]
    norm_num [← map_pow]
    rw [map_ofNat RatFunc.C 4]
    ring
  apply eq_or_eq_neg_of_sq_eq_sq
  calc
    rescaleRat e R ^ 2 = 1 + standardF ^ 2 := hmap
    _ = standardRf ^ 2 := hstandard.symm

end Geometry.Equichordal

theorem _root_.P2M_Sol_414921cc4ad4473297191c14011a39ee.solution {α β γ : ℂ} {f R : RatFunc ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hform : f = RatFunc.C α * RatFunc.X - RatFunc.C β * RatFunc.X⁻¹ + RatFunc.C γ)
    (hsquare : R^2 = 1 + f^2) :
    ∃ e : ℂˣ, rescaleRat e f = standardF ∧
      (rescaleRat e R = standardRf ∨ rescaleRat e R = -standardRf) := by
  obtain ⟨e, he⟩ := normalize_laurent hα hform
    (ratfunc_square_laurent_coefficients hα hβ hform hsquare)
  exact ⟨e, he, normalized_root_sign hsquare e he⟩

